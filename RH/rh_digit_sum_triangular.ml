(* ========================================================================= *)
(* The triangularity estimate. Adding a carry x in an independent context to *)
(* a signal y costs, at depth tau, at most tau times the cost of the sum     *)
(* plus the log alphabet size times tau times the mass of the profile.       *)
(*                                                                           *)
(*   RH_DIGIT_SUM_READ_COST_ADD_LOWER_BOUND                                  *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_finite_read.ml): the read-knowledge   *)
(* rules are no hypothesis (the proofs cite them, theorems of                *)
(* RH/rh_read_free_cost.ml, at the field type A of the cold price,           *)
(* rh_cold_price k P); the group is an abelian idx group g with FINITE       *)
(* carrier; the views V and W have FINITE nonempty carriers; the signals     *)
(* are x, y:idx->idx with values in the carrier; the product of the views    *)
(* is rh_view_prod V W, with the projections ixfst a, ixsnd a; the sum of    *)
(* the signals is taken with group_mul g; the log alphabet size is           *)
(* lib_rlog (&(CARD (group_carrier g))); the profile at depth tau is         *)
(* rh_profile_scale tau f, and the mass of f is rh_profile_mass f.           *)
(* The lemmas RH_DIGIT_SUM_TRIANGULAR_SHALLOW, _AFTER_AUX and _SAME_DEPTH    *)
(* are internal.                                                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_label_mask_cost.ml";;
needs "RH/rh_read_cost_comparison.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_read_free_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_DIGIT_SUM_TRIANGULAR_READ_COST_CONGR = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) y f.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_cold_price_read_cost k P g V x f =
            rh_cold_price_read_cost k P g V y f`,
  MATCH_ACCEPT_TAC RH_READ_COST_COMPARISON_READ_COST_CONGR);;

let RH_DIGIT_SUM_TRIANGULAR_VIEW_LE_CARRIER = prove
 (`!V W:(real^2)view.
        rh_view_le V W ==> rh_view_carrier W SUBSET rh_view_carrier V`,
  REWRITE_TAC[RH_VIEW_LE_DEF; SUBSET] THEN
  MESON_TAC[RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_DIGIT_SUM_TRIANGULAR_VALID_CONGR = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) y f.
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> (rh_cold_price_valid k P g V x f <=>
             rh_cold_price_valid k P g V y f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cold_price_valid] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`W:(real^2)view`; `j:idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a = &0 ==> b = &0`) THEN
  MATCH_MP_TAC RH_DIGIT_SUM_TRIANGULAR_READ_COST_CONGR THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_DIGIT_SUM_TRIANGULAR_VIEW_LE_CARRIER) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; SUBSET; IN_ELIM_THM]);;

let RH_DIGIT_SUM_TRIANGULAR_SHALLOW = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f tw.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        &0 <= tw /\ tw <= &1
        ==> rh_cold_price_read_cost k P g V x (rh_profile_scale tw f) <=
            tw * rh_cold_price_read_cost k P g V x f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_COLD_PRICE_CONVEX_ON_READ_COST) THEN
  ASM_REWRITE_TAC[real_convex_on; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `&1`; `&1 - tw`; `tw:real`]) THEN
  ASM_SMT_TAC[RH_PROFILE_SCALE_ZERO; RH_PROFILE_SCALE_ONE; RH_COLD_PRICE_READ_COST_ZERO]);;

let RH_DIGIT_SUM_TRIANGULAR_AFTER_AUX = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) (J:B->bool)
    (s:B->real^2->bool) (y:idx->idx) f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g (rh_view_read J g V x s)
              (\z. y (rh_shares_base z)) f <=
            rh_cold_price_read_cost k P g V y f +
            lib_rlog (&(CARD (group_carrier g))) *
            rh_profile_mass (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`K:num->bool`; `t:num->real^2->bool`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `V:(real^2)view`; `x:idx->idx`;
                 `rh_profile_mask (J:B->bool) (s:B->real^2->bool)`] RH_COLD_PRICE_READ_COST_NONNEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `g:idx group`; `V:(real^2)view`;
                 `x:idx->idx`; `y:idx->idx`; `J:B->bool`;
                 `s:B->real^2->bool`; `K:num->bool`;
                 `t:num->real^2->bool`] RH_COLD_PRICE_READ_COST_SWAP) THEN
  ASM_SMT_TAC[RH_COLD_PRICE_READ_COST_LE; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY;
    RH_VIEW_REL_READ; RH_SHARES_IN]);;

let RH_DIGIT_SUM_TRIANGULAR_SAME_DEPTH = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (y:idx->idx) (J:B->bool) (s:B->real^2->bool).
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier W ==> y e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g
              (rh_view_read J g (rh_view_prod V W) (\a. x (ixfst a)) s)
              (\z. group_mul g (x (ixfst (rh_shares_base z)))
                               (y (ixsnd (rh_shares_base z))))
              (rh_profile_mask J s) =
            rh_cold_price_read_cost k P g W y (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = rh_view_read (J:B->bool) g (rh_view_prod (V:(real^2)view) W)
                    (\a. (x:idx->idx) (ixfst a)) s` THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (R:(real^2)view)
        ==> ixfst (rh_shares_base z) IN rh_view_carrier (V:(real^2)view) /\
            ixsnd (rh_shares_base z) IN rh_view_carrier (W:(real^2)view)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_IN; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; RH_VIEW_REL_READ;
      RH_VIEW_REL_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (R:(real^2)view)) /\ ~(rh_view_carrier (R:(real^2)view) = {})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_PROD;
                 TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `rh_cold_price_read_cost (k:A ring) P g (R:(real^2)view)
      (\z. (y:idx->idx) (ixsnd (rh_shares_base z)))
      (rh_profile_mask (J:B->bool) s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                   `g:idx group`; `rh_view_prod V (W:(real^2)view)`;
                   `\a. (x:idx->idx) (ixfst a)`; `J:B->bool`;
                   `s:B->real^2->bool`] RH_COLD_PRICE_VALID_OF_READ) THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                    TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[RH_DIGIT_SUM_TRIANGULAR_VALID_CONGR; group_div; GROUP_MUL_ASSOC; GROUP_INV;
      GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (y:idx->idx) (ixsnd (rh_shares_base z))) =
    (\z. (\a. y (ixsnd a)) (rh_shares_prod z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_shares_prod; rh_shares_base; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`; `g:idx group`; `R:(real^2)view`;
                 `\z. (\a. (y:idx->idx) (ixsnd a)) (rh_shares_prod z)`;
                 `J:B->bool`; `s:B->real^2->bool`]
    RH_COLD_PRICE_READ_COST_MASK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_shares_prod; TR_BASIC_IXPAIR; rh_shares_base];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_READ_COST_MASK] THEN
  SUBGOAL_THEN
   `(R:(real^2)view) =
    rh_view_comap
      (rh_shares (J:B->bool) g
         (ixprod (rh_view_carrier (V:(real^2)view))
                 (rh_view_carrier (W:(real^2)view)))
         (\a. (x:idx->idx) (ixfst a)))
      (rh_view_prod (rh_view_read J g V x s) W) rh_shares_prod`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_READ_PROD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`] RH_PRICE_MASK_COST_COMAP) o
     lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_SHARES_FINITE; TR_BASIC_FINITE_IXPROD] THEN
    MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `rh_view_carrier (V:(real^2)view)`;
                   `rh_view_carrier (W:(real^2)view)`; `x:idx->idx`]
      RH_SHARES_PROD) THEN
    ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_READ] THEN
    REWRITE_TAC[BIJ; SURJ; INJ] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_MASK_COST_PROD_SND; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY]);;

let RH_DIGIT_SUM_READ_COST_ADD_LOWER_BOUND = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (y:idx->idx) (f:rh_profile) tau.
        rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier W ==> y e IN group_carrier g) /\
        &0 <= tau /\ tau <= &1
        ==> rh_cold_price_read_cost k P g W y (rh_profile_scale tau f) <=
            tau * (rh_cold_price_read_cost k P g (rh_view_prod V W)
                     (\a. group_mul g (x (ixfst a)) (y (ixsnd a))) f +
                   lib_rlog (&(CARD (group_carrier g))) *
                   (tau * rh_profile_mass f))`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `P:plane_price`; `g:idx group`;
    `V:(real^2)view`; `W:(real^2)view`; `x:idx->idx`; `y:idx->idx`;
    `f:rh_profile`; `tw:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `rh_profile_scale tw f` RH_PROFILE_EXISTS_MASK) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`J0:num->bool`; `s:num->real^2->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `V:(real^2)view`; `W:(real^2)view`;
                 `x:idx->idx`; `y:idx->idx`; `J0:num->bool`;
                 `s:num->real^2->bool`]
    RH_DIGIT_SUM_TRIANGULAR_SAME_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `R = rh_view_read (J0:num->bool) (g:idx group)
                    (rh_view_prod (V:(real^2)view) (W:(real^2)view))
                    (\a. (x:idx->idx) (ixfst a)) (s:num->real^2->bool)` THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (R:(real^2)view)
        ==> group_mul (g:idx group) ((x:idx->idx) (ixfst (rh_shares_base z)))
                        ((y:idx->idx) (ixsnd (rh_shares_base z))) IN
            group_carrier g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_PROD; RH_SHARES_IN; TR_BASIC_IN_IXPROD;
     TR_BASIC_IXPAIR; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (R:(real^2)view)) /\
    ~(rh_view_carrier R = {})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_PROD;
                 TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
                 TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `tw * rh_cold_price_read_cost (k:A ring)
          (P:plane_price) (g:idx group)
          (R:(real^2)view)
          (\z. group_mul g ((x:idx->idx) (ixfst (rh_shares_base z)))
                           ((y:idx->idx) (ixsnd (rh_shares_base z)))) f` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_DIGIT_SUM_TRIANGULAR_SHALLOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tw * rh_profile_mass f =
                rh_profile_mass (rh_profile_mask (J0:num->bool) (s:num->real^2->bool))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_PROFILE_MASS_SCALE]; ALL_TAC] THEN
  EXPAND_TAC "R" THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_TRIANGULAR_AFTER_AUX; RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; GROUP_MUL]);;
