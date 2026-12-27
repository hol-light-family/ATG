(* ========================================================================= *)
(* Comparing a third read with the fresh context (an application of the      *)
(* marginal bound). After two reads of a signal x with values in the         *)
(* integers modulo q^n in a centered view, the normalized cost of a third    *)
(* read of x is at most the normalized cost of the same third read after     *)
(* the same two reads of a fresh value (the identity signal on the bottom    *)
(* view of the group).                                                       *)
(*                                                                           *)
(*   RH_PRICE_MASK_COST_MARGINAL     the comparison of the two costs         *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_read.ml and                          *)
(* RH/rh_marginal_bound.ml).                                                 *)
(* - The price is P with rh_plane_price k (rh_triv_av k) P; the scalar       *)
(*   field has characteristic q: prime q and ring_char k = q.                *)
(* - The group is any idx group g isomorphic to                              *)
(*   integer_mod_group (q EXP n) (as in RH/rh_marginal_bound.ml); x maps     *)
(*   the carrier of V into group_carrier g.                                  *)
(* - The three index sets are finite nonempty sets J:B->bool, K:C->bool,     *)
(*   M:D->bool with families s, t, r of finite site sets. The view after     *)
(*   the two reads is                                                        *)
(*   rh_view_read K g (rh_view_read J g V x s) (\z. x (rh_shares_base z)) t; *)
(*   the fresh side reads the identity signal \z. z on                       *)
(*   rh_view_bot (group_carrier g), the bottom view on the group.            *)
(* - The lemmas RH_MARGINAL_THIRD_READ_... are internal.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_label_read.ml";;
needs "RH/rh_label_read_equiv.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_marginal_bound.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_MARGINAL_THIRD_READ_GENERATOR = prove
 (`!(g:idx group) q n.
        prime q /\ g isomorphic_group integer_mod_group (q EXP n)
        ==> abelian_group g /\ FINITE (group_carrier g) /\
            ?gen. gen IN group_carrier g /\
                  !c. c IN group_carrier g ==> ?m. group_zpow g gen m = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [CONJUNCT1 ISOMORPHIC_GROUP_INTEGER_MOD_GROUP]) THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[CYCLIC_IMP_ABELIAN_GROUP];
    ASM_MESON_TAC[HAS_SIZE];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLIC_GROUP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `gen:idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `gen:idx` THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]]);;

let RH_MARGINAL_THIRD_READ_ZPOW_SUM = prove
 (`!(g:idx group) gen (iota:idx->int) (Ix:K->bool) (c:K->idx) w.
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen (iota c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE Ix /\ (!i. i IN Ix ==> c i IN group_carrier g) /\
        w IN group_carrier g
        ==> group_sum g Ix (\i. group_zpow g w (iota (c i))) =
            group_zpow g w (iota (group_sum g Ix c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m0. group_zpow (g:idx group) gen m0 = w`
  (X_CHOOSE_THEN `m0:int` (SUBST_ALL_TAC o SYM)) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c'. c' IN group_carrier g
         ==> group_zpow g (group_zpow (g:idx group) gen m0) (iota c') =
             group_zpow g c' m0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (g:idx group) Ix (\i. group_zpow g ((c:K->idx) i) m0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GROUP_SUM; ABELIAN_GROUP_SUM_ZPOW; FINITE_RESTRICT]]);;

let RH_MARGINAL_THIRD_READ_COMBO_SUM = prove
 (`!(g:idx group) gen (iota:idx->int) (As:idx->bool) (Ix:K->bool)
    (f:idx->K->idx) (e:idx->idx) (w:idx->idx).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen (iota c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE As /\ FINITE Ix /\
        (!a i. a IN As /\ i IN Ix ==> f a i IN group_carrier g) /\
        (!a. a IN As ==> w a IN group_carrier g) /\
        (!a. a IN As ==> group_sum g Ix (f a) = e a)
        ==> group_sum g Ix
              (\i. group_sum g As (\a. group_zpow g (w a) (iota (f a i)))) =
            group_sum g As (\a. group_zpow g (w a) (iota (e a)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[GROUP_ZPOW; GROUP_SUM_EQ; RH_MARGINAL_THIRD_READ_ZPOW_SUM]);;

let RH_MARGINAL_THIRD_READ_BASE_PAIR = prove
 (`!a b. rh_shares_base (ixpair a b) = a`,
  REWRITE_TAC[rh_shares_base; TR_BASIC_IXPAIR]);;

let RH_MARGINAL_THIRD_READ_PART_PAIR = prove
 (`!(J:B->bool) a f i.
        FINITE J /\ i IN J ==> rh_shares_part J (ixpair a (ixfun J f)) i = f i`,
  SIMP_TAC[rh_shares_part; TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

let RH_MARGINAL_THIRD_READ_SHARES_INTRO = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) e p.
        e IN E /\ (!i. i IN J ==> p i IN group_carrier g) /\
        group_sum g J p = x e
        ==> ixpair e (ixfun J p) IN rh_shares J g E x`,
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN MESON_TAC[]);;

let RH_MARGINAL_THIRD_READ_TRIPLE = prove
 (`!(g:idx group) (J:B->bool) (K:C->bool) (M:D->bool).
        FINITE J /\ FINITE K /\ FINITE M
        ==> !a. a IN rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))
        ==> rh_shares_base (rh_shares_base (rh_shares_base a)) IN group_carrier g /\
            (!i. i IN J ==> rh_shares_part J (rh_shares_base (rh_shares_base a)) i
                            IN group_carrier g) /\
            group_sum g J (rh_shares_part J (rh_shares_base (rh_shares_base a))) =
            rh_shares_base (rh_shares_base (rh_shares_base a)) /\
            (!j. j IN K ==> rh_shares_part K (rh_shares_base a) j IN group_carrier g) /\
            group_sum g K (rh_shares_part K (rh_shares_base a)) =
            rh_shares_base (rh_shares_base (rh_shares_base a)) /\
            (!l. l IN M ==> rh_shares_part M a l IN group_carrier g) /\
            group_sum g M (rh_shares_part M a) =
            rh_shares_base (rh_shares_base (rh_shares_base a))`,
  ASM_SMT_TAC[RH_SHARES_IN]);;

let RH_MARGINAL_THIRD_READ_COMBO_IN = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool) v.
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        v IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)
        ==> ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l))))) IN rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`] TR_BASIC_IXAPP_IN_IXPI)) THEN
  ASM_SIMP_TAC[RH_SHARES_FINITE] THEN DISCH_TAC THEN
  REPEAT(MATCH_MP_TAC RH_MARGINAL_THIRD_READ_SHARES_INTRO THEN
         REWRITE_TAC[RH_MARGINAL_THIRD_READ_BASE_PAIR] THEN
         REPEAT CONJ_TAC THEN TRY(SIMP_TAC[GROUP_SUM; ETA_AX] THEN NO_TAC)) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`]
    RH_MARGINAL_THIRD_READ_COMBO_SUM)) THEN
  ASM_SIMP_TAC[ETA_AX; RH_SHARES_FINITE; RH_MARGINAL_THIRD_READ_TRIPLE]);;

let RH_MARGINAL_THIRD_READ_TRIPLE_ETA = prove
 (`!(g:idx group) (J:B->bool) (K:C->bool) (M:D->bool) a.
        FINITE J /\ FINITE K /\ FINITE M /\ a IN rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))
        ==> a = ixpair (ixpair (ixpair (rh_shares_base (rh_shares_base (rh_shares_base a))) (ixfun J (rh_shares_part J (rh_shares_base (rh_shares_base a))))) (ixfun K (rh_shares_part K (rh_shares_base a)))) (ixfun M (rh_shares_part M a))`,
  ASM_SMT_TAC[RH_SHARES_IN]);;

let RH_MARGINAL_THIRD_READ_DELTA_SUM = prove
 (`!(g:idx group) gen (iota:idx->int) (As:idx->bool) t (f:idx->idx).
        gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen (iota c) = c) /\
        FINITE As /\ t IN As /\ f t IN group_carrier g
        ==> group_sum g As
              (\a. group_zpow g
                     (ixapp As (ixfun As (\a. if a = t then gen else group_id g))
                        a)
                     (iota (f a))) =
            f t`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (g:idx group) (As:idx->bool)
      (\a. if a = (t:idx) then group_zpow g gen ((iota:idx->int) ((f:idx->idx) t))
            else group_id g)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_SUM_EQ; TR_BASIC_IXAPP_IXFUN; GROUP_ZPOW_ID];
    ASM_SIMP_TAC[RH_LABEL_READ_GROUP_SUM_DELTA]]);;

let RH_MARGINAL_THIRD_READ_COMBO_SURJ = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool) t.
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        t IN rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))
        ==> ixfun (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. if a = t then gen else group_id g) IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g) /\
            ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (ixfun (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. if a = t then gen else group_id g)) a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (ixfun (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. if a = t then gen else group_id g)) a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (ixfun (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. if a = t then gen else group_id g)) a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (ixfun (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. if a = t then gen else group_id g)) a) ((iota:idx->int) (rh_shares_part M a l))))) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:idx`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; GROUP_ID; RH_SHARES_FINITE];
    ALL_TAC] THEN
  MP_TAC(INST [`t:idx`,`a:idx`] (SPEC_ALL RH_MARGINAL_THIRD_READ_TRIPLE_ETA)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
    RH_MARGINAL_THIRD_READ_DELTA_SUM)) THEN
  ASM_SIMP_TAC[RH_SHARES_FINITE]);;

let RH_MARGINAL_THIRD_READ_BASES_IN = prove
 (`!(g:idx group) (J:B->bool) (K:C->bool) (M:D->bool) z.
        z IN rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))
        ==> rh_shares_base z IN rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z) /\
            rh_shares_base (rh_shares_base z) IN rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z) /\
            rh_shares_base (rh_shares_base (rh_shares_base z)) IN
            group_carrier g`,
  SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_MARGINAL_THIRD_READ_UREL = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool)
    (s:B->real^2->bool) (t:C->real^2->bool) v v' (r:real^2).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        (!i. i IN J ==> FINITE (s i)) /\ (!j. j IN K ==> FINITE (t j)) /\
        v IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g) /\ v' IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)
        ==> (rh_view_rel (rh_view_comap (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (rh_view_read (K:C->bool) g (rh_view_read (J:B->bool) (g:idx group) (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z) (s:B->real^2->bool)) (\z. rh_shares_base z) (t:C->real^2->bool)) rh_shares_base) r (ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l)))))) (ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part M a l)))))) <=>
             (!i. i IN J /\ (r = vec 0 \/ r IN s i)
                  ==> group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i))) = group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))) /\
             (!j. j IN K /\ (r = vec 0 \/ r IN t j)
                  ==> group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j))) = group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_IN) THEN
  MP_TAC(INST [`v':idx`,`v:idx`] (SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_IN)) THEN
  ASM_SMT_TAC[RH_MARGINAL_THIRD_READ_BASES_IN; RH_MARGINAL_THIRD_READ_BASE_PAIR; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_READ; RH_VIEW_REL_BOT; RH_MARGINAL_THIRD_READ_PART_PAIR]);;

let RH_MARGINAL_THIRD_READ_UPREL = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool)
    (r:D->real^2->bool) v v' (p:real^2).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        (!l. l IN M ==> FINITE (r l)) /\
        v IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g) /\ v' IN ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)
        ==> (rh_view_rel (rh_view_sup (rh_view_copy (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (vec 0:real^2) (rh_shares_part (M:D->bool))) (rh_view_join (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) M (\l. rh_view_copies (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) ((r:D->real^2->bool) l) (\z. rh_shares_part M z l)))) p (ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l)))))) (ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part M a l)))))) <=>
             (!l. l IN M /\ (p = vec 0 \/ p IN r l)
                  ==> group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l))) = group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v' a) ((iota:idx->int) (rh_shares_part M a l)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_IN) THEN
  MP_TAC(INST [`v':idx`,`v:idx`] (SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_IN)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_SUP; RH_VIEW_REL_COPY; RH_VIEW_REL_JOIN;
               RH_VIEW_REL_COPIES] THEN
  ASM_SMT_TAC[RH_LABEL_READ_PART_EQ; RH_MARGINAL_THIRD_READ_PART_PAIR]);;

let RH_MARGINAL_THIRD_READ_LINEAR_U = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool)
    (s:B->real^2->bool) (t:C->real^2->bool).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        (!i. i IN J ==> FINITE (s i)) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_marginal_linear_view g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (rh_view_comap (ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)) (rh_view_comap (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (rh_view_read (K:C->bool) g (rh_view_read (J:B->bool) (g:idx group) (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z) (s:B->real^2->bool)) (\z. rh_shares_base z) (t:C->real^2->bool)) rh_shares_base) (\v. ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `A3 = rh_shares (M:D->bool) g (rh_shares (K:C->bool) g
    (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z))
    (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))` THEN
  MP_TAC(ISPECL [`\x:B#real^2. SND x`; `\x:C#real^2. SND x`]
    sum_RECURSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `site:(B#real^2)+(C#real^2)->real^2`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\(x:B#real^2) (v:idx). group_sum g A3 (\a. group_zpow g (ixapp (A3:idx->bool) v a)
       ((iota:idx->int) (rh_shares_part (J:B->bool) (rh_shares_base (rh_shares_base a))
                           (FST x))))`;
    `\(x:C#real^2) (v:idx). group_sum g A3 (\a. group_zpow g (ixapp (A3:idx->bool) v a)
       ((iota:idx->int) (rh_shares_part (K:C->bool) (rh_shares_base a) (FST x))))`]
    sum_RECURSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(B#real^2)+(C#real^2)->idx->idx`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`g:idx group`; `A3:idx->bool`;
    `IMAGE INL {i,u | i IN (J:B->bool) /\ u IN vec 0 INSERT (s:B->real^2->bool) i} UNION
     IMAGE INR {j,u | j IN (K:C->bool) /\ u IN vec 0 INSERT (t:C->real^2->bool) j}`;
    `site:(B#real^2)+(C#real^2)->real^2`; `L:(B#real^2)+(C#real^2)->idx->idx`]
    RH_MARGINAL_LINEAR_VIEW_INTRO) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_UNION_IMP THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_PRODUCT_DEPENDENT;
      FINITE_INSERT];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B#real^2` THEN DISCH_TAC THEN
      EXISTS_TAC `\a. (iota:idx->int)
                    (rh_shares_part (J:B->bool) (rh_shares_base (rh_shares_base a))
                       (FST (x:B#real^2)))` THEN
      REWRITE_TAC[];
      X_GEN_TAC `x:C#real^2` THEN DISCH_TAC THEN
      EXISTS_TAC `\a. (iota:idx->int)
                    (rh_shares_part (K:C->bool) (rh_shares_base a)
                       (FST (x:C#real^2)))` THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RH_VIEW_EXT] THEN
  MAP_EVERY X_GEN_TAC [`p:real^2`; `v:idx`; `v':idx`] THEN
  ASM_SIMP_TAC[RH_MARGINAL_OBSERVE_REL] THEN
  GEN_REWRITE_TAC LAND_CONV [CONJUNCT2(SPEC_ALL RH_VIEW_REL_COMAP)] THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `v IN ixpi (A3:idx->bool) (\a. group_carrier (g:idx group))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `v' IN ixpi (A3:idx->bool) (\a. group_carrier (g:idx group))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(INST [`p:real^2`,`r:real^2`] (SPEC_ALL RH_MARGINAL_THIRD_READ_UREL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              IN_ELIM_PAIR_THM; IN_INSERT] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

let RH_MARGINAL_THIRD_READ_LINEAR_UP = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool)
    (r:D->real^2->bool).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool) /\
        (!l. l IN M ==> FINITE (r l))
        ==> rh_marginal_linear_view g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (rh_view_comap (ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)) (rh_view_sup (rh_view_copy (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (vec 0:real^2) (rh_shares_part (M:D->bool))) (rh_view_join (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) M (\l. rh_view_copies (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) ((r:D->real^2->bool) l) (\z. rh_shares_part M z l)))) (\v. ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `A3 = rh_shares (M:D->bool) g (rh_shares (K:C->bool) g
    (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z))
    (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))` THEN
  MATCH_MP_TAC(ISPECL
   [`g:idx group`; `A3:idx->bool`;
    `{l,u | l IN (M:D->bool) /\ u IN vec 0 INSERT (r:D->real^2->bool) l}`;
    `SND:D#real^2->real^2`;
    `\(x:D#real^2) (v:idx).
        group_sum g A3
          (\a. group_zpow g (ixapp (A3:idx->bool) v a)
                 ((iota:idx->int) (rh_shares_part (M:D->bool) a (FST x))))`]
    RH_MARGINAL_LINEAR_VIEW_INTRO) THEN
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_INSERT] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:D#real^2` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\a. (iota:idx->int) (rh_shares_part (M:D->bool) a (FST (x:D#real^2)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RH_VIEW_EXT] THEN
  MAP_EVERY X_GEN_TAC [`p:real^2`; `v:idx`; `v':idx`] THEN
  ASM_SIMP_TAC[RH_MARGINAL_OBSERVE_REL; FINITE_PRODUCT_DEPENDENT; FINITE_INSERT;
    RH_VIEW_REL_COMAP] THEN
  ASM_CASES_TAC `v IN ixpi (A3:idx->bool) (\a. group_carrier (g:idx group))` THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `v' IN ixpi (A3:idx->bool) (\a. group_carrier (g:idx group))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_UPREL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_INSERT] THEN
  ASM_SMT_TAC[]);;

let RH_MARGINAL_THIRD_READ_COMAP_COMAP = prove
 (`!X Y (W:(S)view) (f:idx->idx) (h:idx->idx).
        (!y. y IN X ==> h y IN Y)
        ==> rh_view_comap X (rh_view_comap Y W f) h =
            rh_view_comap X W (\y. f (h y))`,
  MATCH_ACCEPT_TAC RH_VIEW_COMAP_COMAP);;

let RH_MARGINAL_THIRD_READ_COMAP_CONGR = prove
 (`!X (W:(S)view) (f:idx->idx) f'.
        (!y. y IN X ==> f y = f' y)
        ==> rh_view_comap X W f = rh_view_comap X W f'`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP]);;

let RH_MARGINAL_THIRD_READ_COMAP_SUP = prove
 (`!X (U:(S)view) U' (f:idx->idx).
        rh_view_sup (rh_view_comap X U f) (rh_view_comap X U' f) =
        rh_view_comap X (rh_view_sup U U') f`,
  REWRITE_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; RH_VIEW_REL_SUP] THEN
  MESON_TAC[]);;

let RH_MARGINAL_THIRD_READ_FRESH_MAP_IN = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) E (x:idx->idx).
        (!e. e IN E ==> x e IN group_carrier g)
        ==> (!y. y IN rh_shares J g E x
                 ==> rh_shares_map_base x y IN
                     rh_shares J g (group_carrier g) (\z:idx. z)) /\
            (!w. w IN rh_shares K g (rh_shares J g E x) (\z. x (rh_shares_base z))
                 ==> rh_shares_map_base (rh_shares_map_base x) w IN
                     rh_shares K g (rh_shares J g (group_carrier g) (\z:idx. z))
                       (\z. rh_shares_base z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_SHARES_MAP_BASE_IN THEN
    EXISTS_TAC `E:idx->bool` THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_SHARES_MAP_BASE_IN THEN
    EXISTS_TAC `rh_shares (J:B->bool) (g:idx group) E (x:idx->idx)` THEN
    ASM_SIMP_TAC[RH_SHARES_MAP_BASE_BASE]]);;

let RH_MARGINAL_THIRD_READ_FRESH_IN = prove
 (`!(J:B->bool) (K:C->bool) (M:D->bool) (g:idx group) E (x:idx->idx) z.
        FINITE J /\ FINITE K /\ FINITE M /\
        (!e. e IN E ==> x e IN group_carrier g) /\
        z IN rh_shares M g
               (rh_shares K g (rh_shares J g E x) (\z. x (rh_shares_base z)))
               (\z. x (rh_shares_base (rh_shares_base z)))
        ==> rh_shares_map_base (rh_shares_map_base (rh_shares_map_base x)) z IN
            rh_shares M g
              (rh_shares K g (rh_shares J g (group_carrier g) (\z:idx. z))
                 (\z. rh_shares_base z))
              (\z. rh_shares_base (rh_shares_base z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_SHARES_MAP_BASE_IN THEN
  EXISTS_TAC `rh_shares (K:C->bool) (g:idx group)
                (rh_shares (J:B->bool) g E (x:idx->idx))
                (\z. x (rh_shares_base z))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_MARGINAL_THIRD_READ_FRESH_MAP_IN) THEN
  ASM_SIMP_TAC[RH_SHARES_MAP_BASE_BASE]);;

let RH_MARGINAL_THIRD_READ_FRESH_REL = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (t:C->real^2->bool) w w' (p:real^2).
        FINITE J /\ FINITE K /\ (!i. i IN J ==> FINITE (s i)) /\
        (!j. j IN K ==> FINITE (t j)) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_view_rel (rh_view_read (K:C->bool) (g:idx group) (rh_view_read (J:B->bool) g (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool)) (\z. x (rh_shares_base z)) (t:C->real^2->bool)) p w w'
        ==> rh_view_rel (rh_view_read (K:C->bool) g (rh_view_read (J:B->bool) (g:idx group) (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z) (s:B->real^2->bool)) (\z. rh_shares_base z) (t:C->real^2->bool)) p
              (rh_shares_map_base (rh_shares_map_base x) w)
              (rh_shares_map_base (rh_shares_map_base x) w')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_MARGINAL_THIRD_READ_FRESH_MAP_IN) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_BOT; RH_SHARES_MAP_BASE_BASE; RH_SHARES_MAP_BASE_PART;
    RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_MARGINAL_THIRD_READ_ACTUAL_EQ = prove
 (`!(g:idx group) (V:(real^2)view) (x:idx->idx) (J:B->bool) (K:C->bool)
    (M:D->bool) s t r.
        FINITE (J:B->bool) /\ FINITE (K:C->bool) /\ FINITE (M:D->bool) /\
        (!i. i IN J ==> FINITE ((s:B->real^2->bool) i)) /\
        (!j. j IN K ==> FINITE ((t:C->real^2->bool) j)) /\
        (!l. l IN M ==> FINITE ((r:D->real^2->bool) l)) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> rh_view_sup (rh_view_comap (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (rh_view_carrier (V:(real^2)view)) (x:idx->idx)) (\z. x (rh_shares_base z))) (\z. x (rh_shares_base (rh_shares_base z)))) (rh_view_read (K:C->bool) (g:idx group) (rh_view_read (J:B->bool) g (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool)) (\z. x (rh_shares_base z)) (t:C->real^2->bool)) rh_shares_base) (rh_view_comap (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (rh_view_carrier (V:(real^2)view)) (x:idx->idx)) (\z. x (rh_shares_base z))) (\z. x (rh_shares_base (rh_shares_base z)))) (rh_view_sup (rh_view_copy (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (vec 0:real^2) (rh_shares_part (M:D->bool))) (rh_view_join (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) M (\l. rh_view_copies (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) ((r:D->real^2->bool) l) (\z. rh_shares_part M z l)))) (rh_shares_map_base (rh_shares_map_base (rh_shares_map_base (x:idx->idx))))) = rh_view_read (M:D->bool) g (rh_view_read (K:C->bool) (g:idx group) (rh_view_read (J:B->bool) g (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool)) (\z. x (rh_shares_base z)) (t:C->real^2->bool)) (\z. x (rh_shares_base (rh_shares_base z))) (r:D->real^2->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B->bool`; `K:C->bool`; `M:D->bool`; `g:idx group`;
                 `rh_view_carrier (V:(real^2)view)`; `x:idx->idx`]
    RH_MARGINAL_THIRD_READ_FRESH_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[RH_VIEW_EXT] THEN
  ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_COPY;
    RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES; RH_LABEL_READ_PART_EQ; RH_SHARES_MAP_BASE_PART]);;

let RH_MARGINAL_THIRD_READ_FRESH_EQ = prove
 (`!(g:idx group) (J:B->bool) (K:C->bool) (M:D->bool) s t r.
        FINITE (J:B->bool) /\ FINITE (K:C->bool) /\ FINITE (M:D->bool) /\
        (!i. i IN J ==> FINITE ((s:B->real^2->bool) i)) /\
        (!j. j IN K ==> FINITE ((t:C->real^2->bool) j)) /\
        (!l. l IN M ==> FINITE ((r:D->real^2->bool) l))
        ==> rh_view_sup (rh_view_comap (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (rh_view_read (K:C->bool) g (rh_view_read (J:B->bool) (g:idx group) (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z) (s:B->real^2->bool)) (\z. rh_shares_base z) (t:C->real^2->bool)) rh_shares_base) (rh_view_sup (rh_view_copy (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (vec 0:real^2) (rh_shares_part (M:D->bool))) (rh_view_join (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) M (\l. rh_view_copies (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) ((r:D->real^2->bool) l) (\z. rh_shares_part M z l)))) = rh_view_read (M:D->bool) g (rh_view_read (K:C->bool) g (rh_view_read (J:B->bool) (g:idx group) (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z) (s:B->real^2->bool)) (\z. rh_shares_base z) (t:C->real^2->bool)) (\z. rh_shares_base (rh_shares_base z)) (r:D->real^2->bool)`,
  ASM_SIMP_TAC[rh_view_read; RH_VIEW_REL_READ; RH_VIEW_REL_BOT]);;

let RH_MARGINAL_THIRD_READ_COMBO_IMAGE = prove
 (`!(g:idx group) gen (iota:idx->int) (J:B->bool) (K:C->bool) (M:D->bool).
        abelian_group g /\ gen IN group_carrier g /\
        (!c. c IN group_carrier g ==> group_zpow g gen ((iota:idx->int) c) = c) /\
        (!c. c IN group_carrier g ==> ?m. group_zpow g gen m = c) /\
        FINITE (group_carrier g) /\ FINITE (J:B->bool) /\ FINITE (K:C->bool) /\
        FINITE (M:D->bool)
        ==> IMAGE (\v. ixpair (ixpair (ixpair (group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a)))))) (ixfun J (\i. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part J (rh_shares_base (rh_shares_base a)) i)))))) (ixfun K (\j. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part K (rh_shares_base a) j)))))) (ixfun M (\l. group_sum g (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_zpow g (ixapp (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) v a) ((iota:idx->int) (rh_shares_part M a l)))))) (ixpi (rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))) (\a. group_carrier g)) = rh_shares (M:D->bool) g (rh_shares (K:C->bool) g (rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)) (\z. rh_shares_base z)) (\z. rh_shares_base (rh_shares_base z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `w:idx` THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:idx` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC RH_MARGINAL_THIRD_READ_COMBO_IN THEN EXISTS_TAC `gen:idx` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(INST [`w:idx`,`t:idx`] (SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_SURJ)) THEN
    ASM_SMT_TAC[]]);;

let RH_PRICE_MASK_COST_MARGINAL = prove
 (`!(k:A ring) (P:plane_price) q n (g:idx group)
    (V:(real^2)view) (x:idx->idx) (J:B->bool) (K:C->bool) (M:D->bool)
    (s:B->real^2->bool) (t:C->real^2->bool) (r:D->real^2->bool).
        rh_plane_price k (rh_triv_av k) P /\ prime q /\ ring_char k = q /\
        g isomorphic_group integer_mod_group (q EXP n) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        FINITE M /\ ~(M = {}) /\ (!l. l IN M ==> FINITE (r l))
        ==> rh_price_mask_cost k P M g
              (rh_view_read K g (rh_view_read J g V x s)
                 (\z. x (rh_shares_base z)) t)
              (\z. x (rh_shares_base (rh_shares_base z))) r <=
            rh_price_mask_cost k P M g
              (rh_view_read K g
                 (rh_view_read J g (rh_view_bot (group_carrier g)) (\z. z) s)
                 (\z. rh_shares_base z) t)
              (\z. rh_shares_base (rh_shares_base z)) r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [rh_plane_price]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_GENERATOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `gen:idx` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `iota = \c:idx. @m:int. group_zpow (g:idx group) gen m = c` THEN
  SUBGOAL_THEN `!c. c IN group_carrier g
                    ==> group_zpow (g:idx group) gen ((iota:idx->int) c) = c`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_marginal_bound (k:A ring) (P:plane_price) (g:idx group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_BOUND; ISOMORPHIC_GROUP_SYM];
    ALL_TAC] THEN
  ABBREV_TAC `E1 = rh_shares (J:B->bool) (g:idx group)
                     (rh_view_carrier (V:(real^2)view)) (x:idx->idx)` THEN
  ABBREV_TAC `E2 = rh_shares (K:C->bool) (g:idx group) (E1:idx->bool)
                     (\z. (x:idx->idx) (rh_shares_base z))` THEN
  ABBREV_TAC `E3 = rh_shares (M:D->bool) (g:idx group) (E2:idx->bool)
                     (\z. (x:idx->idx) (rh_shares_base (rh_shares_base z)))` THEN
  ABBREV_TAC `A1 = rh_shares (J:B->bool) (g:idx group) (group_carrier g) (\z:idx. z)` THEN
  ABBREV_TAC `A2 = rh_shares (K:C->bool) (g:idx group) (A1:idx->bool)
                     (\z. rh_shares_base z)` THEN
  ABBREV_TAC `A3 = rh_shares (M:D->bool) (g:idx group) (A2:idx->bool)
                     (\z. rh_shares_base (rh_shares_base z))` THEN
  ABBREV_TAC `Xg = ixpi (A3:idx->bool) (\a. group_carrier (g:idx group))` THEN
  ABBREV_TAC `R2 = rh_view_read (K:C->bool) (g:idx group)
    (rh_view_read (J:B->bool) g (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool))
    (\z. x (rh_shares_base z)) (t:C->real^2->bool)` THEN
  ABBREV_TAC `F2 = rh_view_read (K:C->bool) (g:idx group)
    (rh_view_read (J:B->bool) g (rh_view_bot (group_carrier g):(real^2)view) (\z:idx. z)
       (s:B->real^2->bool))
    (\z. rh_shares_base z) (t:C->real^2->bool)` THEN
  ABBREV_TAC `UPV = rh_view_sup
    (rh_view_copy (A3:idx->bool) (vec 0:real^2) (rh_shares_part (M:D->bool)))
    (rh_view_join A3 M (\l. rh_view_copies A3 ((r:D->real^2->bool) l)
                             (\z. rh_shares_part M z l)))` THEN
  ABBREV_TAC `combo = \v. ixpair (ixpair (ixpair
    (group_sum (g:idx group) A3 (\a. group_zpow g (ixapp (A3:idx->bool) v a)
       ((iota:idx->int) (rh_shares_base (rh_shares_base (rh_shares_base a))))))
    (ixfun (J:B->bool) (\i. group_sum g A3 (\a. group_zpow g (ixapp A3 v a)
       (iota (rh_shares_part J (rh_shares_base (rh_shares_base a)) i))))))
    (ixfun (K:C->bool) (\j. group_sum g A3 (\a. group_zpow g (ixapp A3 v a)
       (iota (rh_shares_part K (rh_shares_base a) j))))))
    (ixfun (M:D->bool) (\l. group_sum g A3 (\a. group_zpow g (ixapp A3 v a)
       (iota (rh_shares_part M a l)))))` THEN
  SUBGOAL_THEN
   `(!e. e IN E1 ==> rh_shares_base e IN rh_view_carrier (V:(real^2)view)) /\
    (!e. e IN E2 ==> rh_shares_base e IN (E1:idx->bool)) /\
    (!e. e IN E3 ==> rh_shares_base e IN (E2:idx->bool)) /\
    (!e. e IN A3 ==> rh_shares_base e IN (A2:idx->bool))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E3"; "E2"; "E1"; "A3"] THEN
    REWRITE_TAC[RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (A3:idx->bool) /\ FINITE (Xg:idx->bool) /\
    FINITE (E3:idx->bool) /\ ~(E3 = {})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_FINITE; TR_BASIC_FINITE_IXPI; RH_SHARES_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (R2:(real^2)view) = E2 /\ rh_view_carrier (F2:(real^2)view) = A2 /\
    IMAGE rh_shares_base (E3:idx->bool) = E2 /\ IMAGE rh_shares_base (A3:idx->bool) = A2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_BOT; RH_SHARES_BASE_SURJECTIVE;
     RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B->bool`; `K:C->bool`; `M:D->bool`; `g:idx group`;
                 `rh_view_carrier (V:(real^2)view)`; `x:idx->idx`]
    RH_MARGINAL_THIRD_READ_FRESH_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mb") THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_COMBO_IMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "img") THEN
  SUBGOAL_THEN
   `!z. z IN E3
        ==> ?v. v IN (Xg:idx->bool) /\
                (combo:idx->idx) v =
                rh_shares_map_base
                  (rh_shares_map_base (rh_shares_map_base (x:idx->idx))) z`
  MP_TAC THENL
   [USE_THEN "img" (fun im -> USE_THEN "mb" (fun mb ->
      MESON_TAC[mb; REWRITE_RULE[EXTENSION; IN_IMAGE] im]));
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `vars:idx->idx` (LABEL_TAC "vars")) THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_comap E3 (R2:(real^2)view) rh_shares_base) = E3`
  (LABEL_TAC "cVa") THENL
   [MATCH_MP_TAC RH_PRICE_VIEW_API_COMAP_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_le
      (rh_view_comap E3
         (rh_view_comap Xg (rh_view_comap A3 (F2:(real^2)view) rh_shares_base) combo)
         vars)
      (rh_view_center (rh_view_comap E3 (R2:(real^2)view) rh_shares_base))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP] THEN
    MAP_EVERY X_GEN_TAC [`p:real^2`; `z:idx`; `z':idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_SHARES_MAP_BASE_BASE] THEN
    MP_TAC(INST [`rh_shares_base z`,`w:idx`; `rh_shares_base z'`,`w':idx`]
      (SPEC_ALL RH_MARGINAL_THIRD_READ_FRESH_REL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `P:plane_price`;
    `g:idx group`; `rh_view_comap E3 (R2:(real^2)view) rh_shares_base`;
    `A3:idx->bool`; `vars:idx->idx`;
    `rh_view_comap Xg (rh_view_comap A3 (F2:(real^2)view) rh_shares_base) combo`;
    `rh_view_comap Xg (UPV:(real^2)view) combo`] RH_MARGINAL_BOUND_CENTER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_LINEAR_U) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_LINEAR_UP) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cVa" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `rh_view_comap E3 (rh_view_comap Xg (UPV:(real^2)view) combo) vars =
    rh_view_comap E3 UPV
      (rh_shares_map_base (rh_shares_map_base (rh_shares_map_base (x:idx->idx))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_THIRD_READ_COMAP_COMAP;
      RH_MARGINAL_THIRD_READ_COMAP_CONGR];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_ACTUAL_EQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_THIRD_READ_FRESH_EQ) THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RH_MARGINAL_THIRD_READ_COMAP_SUP; RH_PRICE_CENTER_COMAP;
    RH_PRICE_VIEW_API_COMAP_CARRIER; RH_VIEW_REL_READ; rh_price_mask_cost]);;
