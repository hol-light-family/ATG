(* ========================================================================= *)
(* Finite reads in sectors (for part (3) of the theorem on the probe rules   *)
(* of the ERH paper). Adding a finite read to the label system of a Bose     *)
(* system raises its pressure by at least the baseline of the read           *)
(* (RH_BOSE_PRESS_ADD_BASELINE_LE). For a graded array the cost in a sector  *)
(* rises by at least n times the baseline (RH_GRADED_READ_COST_LE; in one    *)
(* sector the n reads are one vector read, whose baseline scales by n:       *)
(* RH_GRADED_READ_BASELINE_POW).                                             *)
(*                                                                           *)
(*   rh_graded_read a J g z s          the graded array a with the read of   *)
(*                                     z on s added to its label system      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml, RH/rh_pressure_bose_press.ml,    *)
(* RH/rh_label_read.ml, RH/rh_label_shares.ml,                               *)
(* RH/rh_read_finite_read.ml).                                               *)
(* - A graded array is a:(A)rh_graded with rh_graded k a (the typing and     *)
(*   FINITE label, row and tap sets); the group is an abelian idx group g    *)
(*   with finite carrier; the index set is a finite nonempty set J:B->bool   *)
(*   of any type; z:idx->idx has values in the group on the labels;          *)
(*   s:B->real^2->bool has FINITE (s i) on J.                                *)
(* - The read of the label view is rh_view_read J g (label) z s, whose       *)
(*   label set is the share set rh_shares J g (labels) z; the base of a      *)
(*   share l is rh_shares_base l. rh_graded_read keeps rows, taps and score  *)
(*   and reads the coefficients at the base labels (an explicit RhGraded     *)
(*   term).                                                                  *)
(* - A cold price is a value function P with rh_cold_price k P; its          *)
(*   pricing is rh_cold_price_pricing k P; the baseline of the read is       *)
(*   rh_price_baseline k P J g s; pressures are extended reals               *)
(*   (rh_bose_press: lib_ereal), compared and added                          *)
(*   with lib_ereal_le and lib_ereal_add, and the real baseline is coerced   *)
(*   by lib_ereal. The pressure of a Bose system is rh_bose_press with the   *)
(*   weight ring_1 (rh_bose_weights k TT) of its own system. The system      *)
(*   with the read is rh_bose_set_label of                                   *)
(*   rh_bose_comap TT (share set) rh_shares_base and the read view.          *)
(* - The finite read law is no hypothesis: the proofs cite its conjuncts     *)
(*   RH_COLD_PRICE_BASELINE_EQ and RH_COLD_PRICE_LE_COST_READ of             *)
(*   RH/rh_read_cost_bounds.ml, at the field type A.                         *)
(* - The lemmas RH_GRADED_READ_... and RH_BOSE_PRESS_READ_... are internal   *)
(*   to the proofs.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "Tensor/rh_price_view_api.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_graded_read = new_definition
 `rh_graded_read (a:(A)rh_graded) (J:B->bool) (g:idx group) (z:idx->idx)
                 (s:B->real^2->bool) =
    RhGraded (rh_view_read J g (rh_graded_label a) z s)
             (rh_graded_x a) (rh_graded_row a) (rh_graded_i a)
             (rh_graded_tap a) (rh_graded_score a)
             (\l d. rh_graded_coeff a (rh_shares_base l) d)`;;

let RH_GRADED_READ_PG_TUPLE = prove
 (`!(g:idx group) n.
     group_operations
       (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))) =
     (ixpow (group_carrier g) n,
      ixfun {i | i < n} (\j. group_id g),
      (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
      (\v w. ixfun {i | i < n}
               (\j. group_mul g (ixapp {i | i < n} v j)
                                (ixapp {i | i < n} w j))))`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT2 group_tybij); ixpow] THEN
  SUBGOAL_THEN `!w i. w IN ixpi {i:num | i < n} (\i. group_carrier (g:idx group)) /\
                      i < n ==> ixapp {i | i < n} w i IN group_carrier g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
           GROUP_ID; GROUP_INV; GROUP_MUL;
           TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ]) THEN
  (REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. group_carrier (g:idx group)`;
                   `x:idx`] TR_BASIC_IXFUN_IXAPP) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 TR_BASIC_IXAPP_IXFUN; GROUP_MUL_LID; GROUP_MUL_RID];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV]]));;

let RH_GRADED_READ_PG = prove
 (`!(g:idx group) n.
     group_carrier
       (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))) =
       ixpow (group_carrier g) n /\
     group_id
       (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))) =
       ixfun {i | i < n} (\j. group_id g) /\
     group_inv
       (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))) =
       (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))) /\
     group_mul
       (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))) =
       (\v w. ixfun {i | i < n}
                (\j. group_mul g (ixapp {i | i < n} v j)
                                 (ixapp {i | i < n} w j)))`,
  ASM_SMT_TAC[RH_GRADED_READ_PG_TUPLE; group_carrier; group_id; group_inv; group_mul]);;

let RH_GRADED_READ_PG_ABELIAN = prove
 (`!(g:idx group) n.
     abelian_group g
     ==> abelian_group
          (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j)))))`,
  ASM_SIMP_TAC[abelian_group; RH_GRADED_READ_PG; ixpow; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT;
    TR_BASIC_IXAPP_IN_IXPI]);;

let RH_GRADED_READ_PG_SUM = prove
 (`!(g:idx group) n (J:B->bool) (P:B->idx).
     abelian_group g /\ FINITE J /\
     (!i. i IN J ==> P i IN ixpow (group_carrier g) n)
     ==> group_sum
          (group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j)))))
          J P =
         ixfun {i | i < n}
           (\j. group_sum g J (\i. ixapp {i | i < n} (P i) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_READ_PG) THEN
  MP_TAC(SPEC_ALL RH_GRADED_READ_PG_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = group (ixpow (group_carrier g) n,
               ixfun {i | i < n} (\j. group_id g),
               (\w. ixfun {i | i < n} (\j. group_inv g (ixapp {i | i < n} w j))),
               (\v w. ixfun {i | i < n}
                        (\j. group_mul g (ixapp {i | i < n} v j)
                                         (ixapp {i | i < n} w j))))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w j. w IN ixpow (group_carrier (g:idx group)) n /\ j < n
                      ==> ixapp {i | i < n} w j IN group_carrier g`
  ASSUME_TAC THENL
   [REWRITE_TAC[ixpow] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. group_carrier (g:idx group)`;
                 `group_sum (G:idx group) (J:B->bool) P`] TR_BASIC_IXFUN_IXAPP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GROUP_SUM]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:idx group`; `g:idx group`;
                 `\w:idx. ixapp {i:num | i < n} w j`; `J:B->bool`; `P:B->idx`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF; group_homomorphism; SUBSET; FORALL_IN_IMAGE;
    TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_GRADED_READ_IXPOW_EQ = prove
 (`!n (f:num->idx) g.
     ixfun {i:num | i < n} f = ixfun {i | i < n} g <=> !j. j < n ==> f j = g j`,
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_GRADED_READ_IXPOW_ETA = prove
 (`!(X:idx->bool) n w.
     w IN ixpow X n ==> ixfun {i:num | i < n} (\j. ixapp {i | i < n} w j) = w`,
  ASM_SMT_TAC[ixpow; ETA_AX; TR_BASIC_IXFUN_IXAPP; FINITE_NUMSEG_LT]);;

let RH_GRADED_READ_INTERLEAVE_IN = prove
 (`!(J:B->bool) (g:idx group) (gn:idx group) (L:idx->bool) (W:idx->bool) z n x.
     FINITE J /\
     group_carrier gn = ixpow (group_carrier g) n /\
     (!P. (!b. b IN J ==> P b IN ixpow (group_carrier g) n)
          ==> group_sum gn J P =
              ixfun {i | i < n} (\j. group_sum g J (\b. ixapp {i | i < n} (P b) j))) /\
     x IN ixprod (ixpow (rh_shares J g L z) n) W
     ==> ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b)))
         IN rh_shares J gn (ixprod (ixpow L n) W)
              (\c. ixfun {i | i < n} (\j. z (ixapp {i | i < n} (ixfst c) j)))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  ABBREV_TAC `u = ixfst (x:idx)` THEN
  SUBGOAL_THEN `!j. j < n ==> ixapp {i:num | i < n} u j IN rh_shares (J:B->bool) g L z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP]; ALL_TAC] THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`ixpair (ixfun {i:num | i < n}
       (\j. rh_shares_base (ixapp {i:num | i < n} u j))) (ixsnd (x:idx))`;
    `\b:B. ixfun {i:num | i < n}
       (\j. rh_shares_part J (ixapp {i:num | i < n} u j) b)`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; ixpow; TR_BASIC_IXFUN_IN_IXPI;
    FINITE_NUMSEG_LT; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!b m. b IN (J:B->bool) /\ m < n
          ==> rh_shares_part J (ixapp {i:num | i < n} u m) b IN group_carrier g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_IN];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN];
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(let tm = `\b:B. ixfun {i:num | i < n} (\j. rh_shares_part J (ixapp {i:num | i < n}
      u j) b)` in fun th -> MP_TAC(SPEC
      tm th)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; ETA_AX] THEN
    ASM_SMT_TAC[RH_SHARES_SUM_PART]]);;

let RH_GRADED_READ_INTERLEAVE_INV_IN = prove
 (`!(J:B->bool) (g:idx group) (gn:idx group) (L:idx->bool) (W:idx->bool) z n y.
     FINITE J /\
     group_carrier gn = ixpow (group_carrier g) n /\
     (!P. (!b. b IN J ==> P b IN ixpow (group_carrier g) n)
          ==> group_sum gn J P =
              ixfun {i | i < n} (\j. group_sum g J (\b. ixapp {i | i < n} (P b) j))) /\
     y IN rh_shares J gn (ixprod (ixpow L n) W)
              (\c. ixfun {i | i < n} (\j. z (ixapp {i | i < n} (ixfst c) j)))
     ==> ixpair (ixfun {i | i < n}
                  (\j. ixpair (ixapp {i | i < n} (ixfst (ixfst y)) j)
                              (ixfun J (\b. ixapp {i | i < n}
                                               (ixapp J (ixsnd y) b) j))))
                (ixsnd (ixfst y))
         IN ixprod (ixpow (rh_shares J g L z) n) W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "hg")
      (MP_TAC o REWRITE_RULE[rh_shares; IN_ELIM_THM])))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:idx` (X_CHOOSE_THEN `p:B->idx`
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "hsum"))) SUBST1_TAC))) THEN
  SUBGOAL_THEN `!b. b IN (J:B->bool) ==> (p:B->idx) b IN ixpow (group_carrier g) n`
  (LABEL_TAC "pin") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
              TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
  EXISTS_TAC `ixapp {i:num | i < n} (ixfst c) m` THEN
  EXISTS_TAC `\b:B. ixapp {i:num | i < n} (ixapp J (ixfun J (p:B->idx)) b) m` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_PRICE_POWER_IXPOW_APP THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum g (J:B->bool) (\b. ixapp {i:num | i < n} ((p:B->idx) b) m)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_GRADED_READ_IXPOW_EQ]);;

let RH_GRADED_READ_INTERLEAVE_INV_L = prove
 (`!(J:B->bool) (g:idx group) (L:idx->bool) (W:idx->bool) z n x.
     FINITE J /\ x IN ixprod (ixpow (rh_shares J g L z) n) W
     ==> (\y. ixpair (ixfun {i | i < n}
                       (\j. ixpair (ixapp {i | i < n} (ixfst (ixfst y)) j)
                                   (ixfun J (\b. ixapp {i | i < n}
                                                   (ixapp J (ixsnd y) b) j))))
                     (ixsnd (ixfst y)))
         (ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b)))) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP RH_GRADED_READ_IXPOW_ETA th)]) THEN
  REWRITE_TAC[RH_GRADED_READ_IXPOW_EQ] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ABBREV_TAC `um = ixapp {i:num | i < n} (ixfst (x:idx)) m` THEN
  SUBGOAL_THEN `um IN rh_shares (J:B->bool) g L z` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXAPP_IXFUN] THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `L:idx->bool`; `z:idx->idx`;
                 `um:idx`] RH_SHARES_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [last(CONJUNCTS th)]) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN;
    TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]);;

let RH_GRADED_READ_INTERLEAVE_INV_R = prove
 (`!(J:B->bool) (g:idx group) (gn:idx group) (L:idx->bool) (W:idx->bool) z n y.
     FINITE J /\
     group_carrier gn = ixpow (group_carrier g) n /\
     y IN rh_shares J gn (ixprod (ixpow L n) W)
              (\c. ixfun {i | i < n} (\j. z (ixapp {i | i < n} (ixfst c) j)))
     ==> (\x. ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b))))
         (ixpair (ixfun {i | i < n}
                  (\j. ixpair (ixapp {i | i < n} (ixfst (ixfst y)) j)
                              (ixfun J (\b. ixapp {i | i < n}
                                               (ixapp J (ixsnd y) b) j))))
                (ixsnd (ixfst y))) = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o REWRITE_RULE[rh_shares; IN_ELIM_THM]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:idx` (X_CHOOSE_THEN `p:B->idx`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `c:idx`)) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [GSYM(MATCH_MP RH_GRADED_READ_IXPOW_ETA th)]) THEN
    ASM_SIMP_TAC[RH_GRADED_READ_IXPOW_EQ; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN; rh_shares_base;
      TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN X_GEN_TAC `b:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP RH_GRADED_READ_IXPOW_ETA th)]) THEN
  ASM_SIMP_TAC[RH_GRADED_READ_IXPOW_EQ; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN; rh_shares_part;
    TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

let RH_GRADED_READ_BIJ_INVERSE = prove
 (`!(f:A->B) (g:B->A) s t.
     (!x. x IN s ==> f x IN t) /\ (!y. y IN t ==> g y IN s) /\
     (!x. x IN s ==> g (f x) = x) /\ (!y. y IN t ==> f (g y) = y)
     ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let RH_GRADED_READ_INTERLEAVE_BIJ = prove
 (`!(J:B->bool) (g:idx group) (gn:idx group) (L:idx->bool) (W:idx->bool) z n.
     FINITE J /\
     group_carrier gn = ixpow (group_carrier g) n /\
     (!P. (!b. b IN J ==> P b IN ixpow (group_carrier g) n)
          ==> group_sum gn J P =
              ixfun {i | i < n} (\j. group_sum g J (\b. ixapp {i | i < n} (P b) j)))
     ==> BIJ (\x. ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b))))
             (ixprod (ixpow (rh_shares J g L z) n) W)
             (rh_shares J gn (ixprod (ixpow L n) W)
                (\c. ixfun {i | i < n} (\j. z (ixapp {i | i < n} (ixfst c) j))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_GRADED_READ_BIJ_INVERSE THEN
  EXISTS_TAC
   `\y. ixpair (ixfun {i:num | i < n}
                  (\j. ixpair (ixapp {i:num | i < n} (ixfst (ixfst y)) j)
                              (ixfun (J:B->bool) (\b. ixapp {i:num | i < n}
                                               (ixapp J (ixsnd y) b) j))))
                (ixsnd (ixfst y))` THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC RH_GRADED_READ_INTERLEAVE_IN THEN
    EXISTS_TAC `g:idx group` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN MATCH_MP_TAC RH_GRADED_READ_INTERLEAVE_INV_IN THEN
    EXISTS_TAC `gn:idx group` THEN ASM_REWRITE_TAC[];
    MP_TAC(BETA_RULE(SPEC_ALL RH_GRADED_READ_INTERLEAVE_INV_L)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(BETA_RULE(INST [`x:idx`,`y:idx`]
      (SPEC_ALL RH_GRADED_READ_INTERLEAVE_INV_R))) THEN
    ASM_REWRITE_TAC[]]);;

let RH_GRADED_READ_SHARES_EQ = prove
 (`!(J:B->bool) (g:idx group) E x p q.
     FINITE J /\ p IN rh_shares J g E x /\ q IN rh_shares J g E x
     ==> (p = q <=>
          rh_shares_base p = rh_shares_base q /\
          (!i. i IN J ==> rh_shares_part J p i = rh_shares_part J q i))`,
  ASM_SMT_TAC[RH_SHARES_EXT]);;

let RH_GRADED_READ_VIEW = prove
 (`!(J:B->bool) (g:idx group) (gn:idx group) (La:(real^2)view) (Dg:(real^2)view)
    z s n.
     FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
     group_carrier gn = ixpow (group_carrier g) n /\
     (!P. (!b. b IN J ==> P b IN ixpow (group_carrier g) n)
          ==> group_sum gn J P =
              ixfun {i | i < n} (\j. group_sum g J (\b. ixapp {i | i < n} (P b) j)))
     ==> rh_view_comap
           (ixprod (ixpow (rh_shares J g (rh_view_carrier La) z) n)
                   (rh_view_carrier Dg))
           (rh_view_read J gn (rh_view_prod (rh_view_pow (rh_view_center La) n) Dg)
              (\c. ixfun {i | i < n} (\j. z (ixapp {i | i < n} (ixfst c) j))) s)
           (\x. ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b)))) =
         rh_view_prod (rh_view_pow (rh_view_center (rh_view_read J g La z s)) n) Dg`,
  (REPEAT STRIP_TAC THEN
  ABBREV_TAC `Sh = rh_shares (J:B->bool) g (rh_view_carrier (La:(real^2)view)) z` THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `La:(real^2)view`; `z:idx->idx`;
                 `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B->bool`; `gn:idx group`;
    `rh_view_prod (rh_view_pow (rh_view_center (La:(real^2)view)) n) Dg`;
    `\c. ixfun {i:num | i < n} (\j. (z:idx->idx) (ixapp {i:num | i < n} (ixfst c) j))`;
    `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RH_VIEW_EXT] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `x:idx`; `y:idx`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER]) THEN
  (ASM_CASES_TAC `(x:idx) IN ixprod (ixpow Sh n) (rh_view_carrier (Dg:(real^2)view))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:idx) IN ixprod (ixpow Sh n) (rh_view_carrier (Dg:(real^2)view))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `gn:idx group`;
    `rh_view_carrier (La:(real^2)view)`; `rh_view_carrier (Dg:(real^2)view)`;
    `z:idx->idx`; `n:num`; `x:idx`] RH_GRADED_READ_INTERLEAVE_IN) THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `gn:idx group`;
    `rh_view_carrier (La:(real^2)view)`; `rh_view_carrier (Dg:(real^2)view)`;
    `z:idx->idx`; `n:num`; `y:idx`] RH_GRADED_READ_INTERLEAVE_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o
    check ((=) `x:idx` o lhand o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o
    check ((=) `y:idx` o lhand o concl)) THEN
  ASM_SIMP_TAC[RH_READ_FINITE_BASE_PAIR; RH_READ_FRESH_PART_PAIR;
               RH_GRADED_READ_IXPOW_EQ;
               TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW;
               TR_BASIC_IXPAIR_IN_IXPROD]) THEN
  (SUBGOAL_THEN
   `(!j. j < n ==> ixapp {i:num | i < n} (ixfst x) j IN Sh) /\
    (!j. j < n ==> ixapp {i:num | i < n} (ixfst y) j IN Sh)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < n ==> rh_shares_base (ixapp {i:num | i < n} (ixfst x) j) IN
                   rh_view_carrier (La:(real^2)view)) /\
    (!j. j < n ==> rh_shares_base (ixapp {i:num | i < n} (ixfst y) j) IN
                   rh_view_carrier La)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (ixapp {i:num | i < n} (ixfst x) j = ixapp {i:num | i < n} (ixfst y) j <=>
             rh_shares_base (ixapp {i:num | i < n} (ixfst x) j) =
             rh_shares_base (ixapp {i:num | i < n} (ixfst y) j) /\
             (!i. i IN (J:B->bool)
                  ==> rh_shares_part J (ixapp {i:num | i < n} (ixfst x) j) i =
                      rh_shares_part J (ixapp {i:num | i < n} (ixfst y) j) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_READ_SHARES_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN;
               TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW]) THEN
  (SMT_TAC[]));;

let RH_GRADED_READ_ACCESSORS = prove
 (`!(a:(A)rh_graded) (J:B->bool) g z s.
     rh_graded_label (rh_graded_read a J g z s) =
       rh_view_read J g (rh_graded_label a) z s /\
     rh_graded_x (rh_graded_read a J g z s) = rh_graded_x a /\
     rh_graded_row (rh_graded_read a J g z s) = rh_graded_row a /\
     rh_graded_i (rh_graded_read a J g z s) = rh_graded_i a /\
     rh_graded_tap (rh_graded_read a J g z s) = rh_graded_tap a /\
     rh_graded_score (rh_graded_read a J g z s) = rh_graded_score a /\
     (!l d. rh_graded_coeff (rh_graded_read a J g z s) l d =
            rh_graded_coeff a (rh_shares_base l) d)`,
  REWRITE_TAC[rh_graded_read; rh_graded_label; rh_graded_x; rh_graded_row;
              rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_coeff]);;

let RH_GRADED_READ_DERIVED = prove
 (`!(a:(A)rh_graded) (J:B->bool) g z s n d.
     rh_graded_degree_view (rh_graded_read a J g z s) = rh_graded_degree_view a /\
     rh_graded_degrees (rh_graded_read a J g z s) = rh_graded_degrees a /\
     rh_graded_decode (rh_graded_read a J g z s) = rh_graded_decode a /\
     rh_graded_sector_view (rh_graded_read a J g z s) n d =
       rh_view_prod
         (rh_view_pow (rh_view_center (rh_view_read J g (rh_graded_label a) z s)) n)
         (rh_view_comap (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
            (rh_view_pow (rh_graded_degree_view a) n) (\c. c)) /\
     rh_graded_sector_view a n d =
       rh_view_prod (rh_view_pow (rh_view_center (rh_graded_label a)) n)
         (rh_view_comap (rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n d)
            (rh_view_pow (rh_graded_degree_view a) n) (\c. c))`,
  ASM_SMT_TAC[rh_graded_degree_view; rh_graded_degrees; rh_graded_decode; rh_graded_sector_view;
    RH_GRADED_READ_ACCESSORS; FUN_EQ_THM]);;

let RH_GRADED_READ_L = prove
 (`!(a:(A)rh_graded) (J:B->bool) g z s.
     FINITE J /\ (!i. i IN J ==> FINITE (s i))
     ==> rh_graded_l (rh_graded_read a J g z s) =
         rh_shares J g (rh_graded_l a) z`,
  ASM_SMT_TAC[rh_graded_l; RH_GRADED_READ_ACCESSORS; RH_VIEW_REL_READ]);;

let RH_GRADED_READ_BASELINE_POW = prove
 (`!(k:A ring) P (J:B->bool) (g:idx group) (gn:idx group) s n.
     rh_cold_price k P /\
     abelian_group g /\ abelian_group gn /\
     FINITE (group_carrier g) /\ FINITE (group_carrier gn) /\
     CARD (group_carrier gn) = CARD (group_carrier g) EXP n /\
     FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
     ==> rh_price_baseline k P J gn s = &n * rh_price_baseline k P J g s`,
  ASM_SMT_TAC[RH_COLD_PRICE_BASELINE_EQ; CARD_EQ_0; GROUP_ID; lib_rlog;
    REAL_OF_NUM_POW; LOG_POW]);;

let RH_GRADED_READ_COLD = prove
 (`!(k:A ring) P.
     rh_cold_price k P
     ==> rh_flex_price k (rh_triv_av k) P /\ rh_plane_price k (rh_triv_av k) P`,
  SIMP_TAC[rh_cold_price; rh_price; rh_plane_price]);;

let RH_GRADED_READ_SECTOR = prove
 (`!(k:A ring) (a:(A)rh_graded) (J:B->bool) g z s n d x.
     rh_graded_sector k a n d
       (rh_shares_base
         (ixpair (ixpair (ixfun {i | i < n}
                           (\j. rh_shares_base (ixapp {i | i < n} (ixfst x) j)))
                        (ixsnd x))
                 (ixfun J (\b. ixfun {i | i < n}
                   (\j. rh_shares_part J (ixapp {i | i < n} (ixfst x) j) b))))) =
     rh_graded_sector k (rh_graded_read a J g z s) n d x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_graded_sector; RH_READ_FINITE_BASE_PAIR; TR_BASIC_IXPAIR;
              RH_GRADED_READ_ACCESSORS; RH_GRADED_READ_DERIVED] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]);;

let RH_GRADED_READ_COST_LE = prove
 (`!(k:A ring) P (a:(A)rh_graded) (J:B->bool) (g:idx group) (gn:idx group) z s n d.
     rh_cold_price k P /\ rh_graded k a /\
     abelian_group g /\ FINITE (group_carrier g) /\
     (!e. e IN rh_graded_l a ==> z e IN group_carrier g) /\
     FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
     abelian_group gn /\ FINITE (group_carrier gn) /\
     CARD (group_carrier gn) = CARD (group_carrier g) EXP n /\
     group_carrier gn = ixpow (group_carrier g) n /\
     (!Q. (!b. b IN J ==> Q b IN ixpow (group_carrier g) n)
          ==> group_sum gn J Q =
              ixfun {i | i < n} (\j. group_sum g J (\b. ixapp {i | i < n} (Q b) j))) /\
     d IN rh_graded_degrees a
     ==> rh_bot_le
           (rh_bot_add (rh_graded_cost k a P n d)
                       (SOME (&n * rh_price_baseline k P J g s)))
           (rh_graded_cost k (rh_graded_read a J g z s) P n d)`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_graded]) THEN
  MP_TAC(SPEC_ALL RH_GRADED_READ_BASELINE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rh_graded_cost; RH_GRADED_READ_DERIVED] THEN
  ABBREV_TAC `Dg = rh_view_comap
      (rh_graded_word_codes (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n d)
      (rh_view_pow (rh_graded_degree_view a) n) (\c. c)` THEN
  ABBREV_TAC `La = rh_graded_label (a:(A)rh_graded)` THEN
  SUBGOAL_THEN `rh_view_carrier (La:(real^2)view) = rh_graded_l (a:(A)rh_graded)`
  ASSUME_TAC THENL [EXPAND_TAC "La" THEN REWRITE_TAC[rh_graded_l]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `FINITE (rh_view_carrier (rh_view_prod (rh_view_pow (rh_view_center (La:(real^2)view)) n) Dg)) /\
    FINITE (rh_view_carrier (rh_view_prod (rh_view_pow
       (rh_view_center (rh_view_read (J:B->bool) g La z s)) n) Dg))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_READ_DERIVED; RH_GRADED_READ_ACCESSORS;
     RH_GRADED_READ_L; RH_SHARES_FINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `La:(real^2)view`; `z:idx->idx`;
                 `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B->bool`; `gn:idx group`;
    `rh_view_prod (rh_view_pow (rh_view_center (La:(real^2)view)) n) Dg`;
    `\c. ixfun {i:num | i < n} (\j. (z:idx->idx) (ixapp {i:num | i < n} (ixfst c) j))`;
    `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`; `P:plane_price`;
    `rh_view_prod (rh_view_pow (rh_view_center (rh_view_read (J:B->bool) g La z s)) n) Dg`;
    `rh_view_read (J:B->bool) gn (rh_view_prod (rh_view_pow (rh_view_center La) n) Dg)
       (\c. ixfun {i:num | i < n} (\j. (z:idx->idx) (ixapp {i:num | i < n} (ixfst c) j))) s`;
    `\x. ixpair (ixpair (ixfun {i:num | i < n}
                  (\j. rh_shares_base (ixapp {i:num | i < n} (ixfst x) j))) (ixsnd x))
                (ixfun (J:B->bool) (\b. ixfun {i:num | i < n}
                  (\j. rh_shares_part J (ixapp {i:num | i < n} (ixfst x) j) b)))`;
    `rh_graded_sector (k:A ring) (rh_graded_read a (J:B->bool) g z s) n d`;
    `\w. rh_graded_sector (k:A ring) a n d (rh_shares_base w)`]
    RH_PRICE_COST_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_READ_COLD; RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_GRADED_READ_INTERLEAVE_BIJ THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC_ALL RH_GRADED_READ_VIEW) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[rh_graded_sector; RING_PRODUCT];
      REWRITE_TAC[RH_GRADED_READ_SECTOR]];
    DISCH_THEN SUBST1_TAC]) THEN
  (MATCH_MP_TAC RH_COLD_PRICE_LE_COST_READ THEN ASM_REWRITE_TAC[rh_graded_sector; RING_PRODUCT;
     RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER; TR_TENSOR_PRICE_POWER_IXFUN_IN_IXPOW;
     TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_PRICE_POWER_IXPOW_APP THEN ASM_REWRITE_TAC[]));;

let RH_BOSE_PRESS_READ_COST_CONGR = prove
 (`!(k:A ring) v (P:flex_price) V TT U.
     rh_flex_price k v P /\ FINITE (rh_view_carrier V) /\
     (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
     (!x. x IN rh_view_carrier V ==> U x = TT x)
     ==> rh_price_cost k P V TT = rh_price_cost k P V U`,
  ASM_SMT_TAC[RH_PRICE_COST_EQUIV; RH_VIEW_COMAP_ID; BIJ; INJ; SURJ]);;

let RH_BOSE_PRESS_READ_POWERS_CONGR = prove
 (`!(r:A ring) TT UU d.
     rh_bose_l TT = rh_bose_l UU /\ rh_bose_x TT = rh_bose_x UU /\
     rh_bose_i TT = rh_bose_i UU /\ rh_bose_tap TT = rh_bose_tap UU
     ==> rh_bose_powers r TT d = rh_bose_powers r UU d`,
  SIMP_TAC[rh_bose_powers; rh_bose_signals]);;

let RH_BOSE_PRESS_READ_SYSTEM = prove
 (`!(k:A ring) TT (J:B->bool) g z s.
     rh_bose k TT /\ FINITE J /\ (!i. i IN J ==> FINITE (s i))
     ==> rh_bose k
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) /\
         rh_bose_l
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) =
           rh_shares J g (rh_bose_l TT) z /\
         rh_bose_label
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) =
           rh_view_read J g (rh_bose_label TT) z s /\
         rh_bose_x
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) = rh_bose_x TT /\
         rh_bose_row
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) = rh_bose_row TT /\
         rh_bose_i
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) = rh_bose_i TT /\
         rh_bose_loc
           (rh_bose_set_label
              (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z) rh_shares_base)
              (rh_view_read J g (rh_bose_label TT) z s)) = rh_bose_loc TT /\
         (!e l. l IN rh_shares J g (rh_bose_l TT) z
                ==> rh_bose_powers k
                      (rh_bose_set_label
                         (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z)
                                        rh_shares_base)
                         (rh_view_read J g (rh_bose_label TT) z s)) e l =
                    rh_bose_powers k TT e (rh_shares_base l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `TT:(A)rh_bose`;
    `rh_shares (J:B->bool) g (rh_bose_l (TT:(A)rh_bose)) z`;
    `rh_shares_base`] RH_BOSE_COMAP) THEN
  ASM_SIMP_TAC[RH_LABEL_READ_SHARES_BASE_IN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_SET_LABEL; RH_VIEW_REL_READ; rh_bose_l] THEN
  REWRITE_TAC[rh_bose_set_label; rh_bose_comap; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_REL_READ];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `TT:(A)rh_bose`;
    `rh_shares (J:B->bool) g (rh_bose_l (TT:(A)rh_bose)) z`;
    `rh_shares_base`; `e:idx->num`] RH_BOSE_POWERS_COMAP) THEN
  ASM_SIMP_TAC[RH_LABEL_READ_SHARES_BASE_IN; rh_bose_l] THEN
  DISCH_THEN(MP_TAC o C AP_THM `l:idx`) THEN
  ASM_SIMP_TAC[RH_SIGNAL_COMAP_APPLY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN ASM_SMT_TAC[RH_BOSE_PRESS_READ_POWERS_CONGR; rh_bose_comap; rh_bose_x; rh_bose_i;
    rh_bose_tap; rh_bose_l; rh_bose_label; RH_VIEW_REL_READ]);;

let RH_BOSE_PRESS_ADD_BASELINE_LE = prove
 (`!(k:A ring) (P:plane_price) (TT:(A)rh_bose)
    (J:B->bool) (g:idx group) (z:idx->idx) (s:B->real^2->bool) (t:real).
        rh_cold_price k P /\ rh_bose k TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_bose_l TT ==> z e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> lib_ereal_le
              (lib_ereal_add
                 (rh_bose_press k TT (rh_cold_price_pricing k P) t
                    (ring_1 (rh_bose_weights k TT)))
                 (lib_ereal (rh_price_baseline k P J g s)))
              (rh_bose_press k
                 (rh_bose_set_label
                    (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z)
                                   rh_shares_base)
                    (rh_view_read J g (rh_bose_label TT) z s))
                 (rh_cold_price_pricing k P) t
                 (ring_1 (rh_bose_weights k
                    (rh_bose_set_label
                       (rh_bose_comap TT (rh_shares J g (rh_bose_l TT) z)
                                      rh_shares_base)
                       (rh_view_read J g (rh_bose_label TT) z s)))))`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_PRESS_READ_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `TT' = rh_bose_set_label
                    (rh_bose_comap (TT:(A)rh_bose)
                       (rh_shares (J:B->bool) g (rh_bose_l TT) z) rh_shares_base)
                    (rh_view_read J g (rh_bose_label TT) z s)` THEN
  ABBREV_TAC `Sh = rh_shares (J:B->bool) g (rh_bose_l (TT:(A)rh_bose)) z` THEN
  ASM_SIMP_TAC[rh_bose_press; rh_cold_price_pricing; rh_pricing_map; rh_pricing_price; GSYM I_DEF;
    RH_BOSE_MAP_ID]) THEN
  (SUBGOAL_THEN `FINITE (Sh:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Sh" THEN MATCH_MP_TAC RH_SHARES_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_ADD_LE THEN
  MAP_EVERY EXISTS_TAC [`rh_triv_av (k:A ring)`; `rh_triv_av (k:A ring)`] THEN
  ASM_SIMP_TAC[RH_GRADED_READ_COLD; RH_BOSE_GRADED; rh_bose_graded; rh_graded_x; rh_graded_i;
    rh_graded_score] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[rh_bose_score]; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_bose_graded]) THEN
  (REWRITE_TAC[ETA_AX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `A = rh_bose_graded (k:A ring) TT t (ring_1 (rh_bose_weights k TT))` THEN
  SUBGOAL_THEN `rh_graded k (A:(A)rh_graded)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC RH_BOSE_GRADED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_label (A:(A)rh_graded) = rh_bose_label (TT:(A)rh_bose) /\
                rh_graded_x A = rh_bose_x TT /\ rh_graded_i A = rh_bose_i TT /\
                rh_graded_l A = rh_bose_l TT /\
                (!l dd. rh_graded_coeff A l dd =
                        poly_mul k (ring_1 (rh_bose_weights k TT) l)
                          (rh_bose_powers k TT (SND dd) l) (FST dd))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_i; rh_graded_l;
     rh_graded_coeff; rh_bose_l];
    ALL_TAC]) THEN
  (MATCH_MP_TAC(MESON[] `!(x:real option) y y'. rh_bot_le x y /\ y = y' ==> rh_bot_le x y'`) THEN
  EXISTS_TAC `rh_graded_cost (k:A ring) (rh_graded_read A (J:B->bool) g z s) P n d` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_GRADED_READ_COST_LE THEN
    EXISTS_TAC
     `group (ixpow (group_carrier (g:idx group)) n,
             ixfun {i:num | i < n} (\j. group_id g),
             (\w. ixfun {i:num | i < n} (\j. group_inv g (ixapp {i:num | i < n} w j))),
             (\v w. ixfun {i:num | i < n}
                      (\j. group_mul g (ixapp {i:num | i < n} v j)
                                       (ixapp {i:num | i < n} w j))))` THEN
    ASM_SIMP_TAC[RH_GRADED_READ_PG; RH_GRADED_READ_PG_ABELIAN; TR_BASIC_FINITE_IXPOW;
      TR_BASIC_CARD_IXPOW; RH_GRADED_READ_PG_SUM];
    ALL_TAC]) THEN
  (W(fun (asl,w) ->
    let bterm = rand(rator(rator(rator(rand w)))) in
    SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(mk_comb(`rh_graded_sector_view:(A)rh_graded->num->(idx->num)#(idx->num)->(real^2)view`, bterm), `n:num`), `d:(idx->num)#(idx->num)`),
                        `rh_graded_sector_view (rh_graded_read (A:(A)rh_graded) (J:B->bool) g z s) n d`))
    ASSUME_TAC) THENL
   [ASM_SMT_TAC[rh_graded_sector_view; rh_graded_degree_view; RH_GRADED_READ_ACCESSORS;
     rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_row; rh_graded_i; rh_graded_tap];
    ALL_TAC]) THEN
  (REWRITE_TAC[rh_graded_cost] THEN POP_ASSUM(fun th -> REWRITE_TAC[th])) THEN
  (MATCH_MP_TAC RH_BOSE_PRESS_READ_COST_CONGR THEN
  EXISTS_TAC `rh_triv_av (k:A ring)` THEN ASM_SIMP_TAC[RH_GRADED_READ_COLD] THEN
  SUBGOAL_THEN `rh_graded_l (rh_graded_read (A:(A)rh_graded) (J:B->bool) g z s) = Sh /\
                rh_graded_degrees (rh_graded_read A J g z s) = rh_graded_degrees A /\
                rh_graded_x (rh_graded_read A J g z s) = rh_bose_x (TT:(A)rh_bose) /\
                rh_graded_i (rh_graded_read A J g z s) = rh_bose_i TT`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_READ_L; RH_GRADED_READ_DERIVED; RH_GRADED_READ_ACCESSORS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_graded_read (A:(A)rh_graded) (J:B->bool) g z s`; `n:num`;
                 `d:(idx->num)#(idx->num)`] RH_GRADED_SECTOR_VIEW_FINITE) THEN
  MP_TAC(ISPECL [`rh_graded_read (A:(A)rh_graded) (J:B->bool) g z s`; `n:num`;
                 `d:(idx->num)#(idx->num)`] RH_GRADED_SECTOR_VIEW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[rh_graded_indices] THEN DISCH_TAC THEN ASM_REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
  CONJ_TAC THENL [REWRITE_TAC[rh_graded_sector; RING_PRODUCT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:idx`; `w:idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_sector; TR_BASIC_IXPAIR] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_shares_base (ixapp {i:num | i < n} u m) IN rh_bose_l (TT:(A)rh_bose)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_LABEL_READ_SHARES_BASE_IN THEN
    MAP_EVERY EXISTS_TAC [`J:B->bool`; `g:idx group`; `z:idx->idx`] THEN
    ASM_SIMP_TAC[TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_GRADED_READ_ACCESSORS; rh_graded_coeff; rh_graded_decode; rh_graded_x;
    rh_graded_i; TR_TENSOR_PRICE_POWER_IXPOW_APP; rh_bose_weights; RH_BOSE_WEIGHT_RING;
    RESTRICTION]));;
