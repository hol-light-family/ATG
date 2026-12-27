(* ========================================================================= *)
(* Perturbation into masks. A mask approximates any finite nonempty minimum  *)
(* of PL profiles from strictly below, with each clause dominating an        *)
(* assigned target minus the same error (RH_MASK_EXISTS_APPROX); in          *)
(* particular every PL profile is uniformly approximated from strictly       *)
(* below by a mask profile (RH_MASK_EXISTS_PROFILE).                         *)
(*                                                                           *)
(* Encoding: masks are those of RH/rh_pressure_mask_basic.ml (record         *)
(* rh_mask, validity rh_mask_valid, clauses rh_mask_clause M c for c in the  *)
(* clause index set ixoption (rh_mask_y M)). The index set of the minimum    *)
(* is a finite nonempty set k:A->bool of an arbitrary type A; the family of  *)
(* profiles is f:A->pl (used on k); the assignment is a function pi:idx->A   *)
(* with values in k on the clause indices. The value of f at x is            *)
(* rh_pl_fun f x. The mask produced is valid. The convex case,               *)
(* RH_MASK_APPROX_CVX, is internal.                                          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_basic.ml";;
needs "RH/rh_pressure_pl_cvx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: codes for finite index sets (the code of pairs is        *)
(* RH_MASK_APPROX_PAIR_CODE of RH/rh_pressure_mask_basic.ml), the convex     *)
(* case.                                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_APPROX_HD_IXSOME = prove
 (`!y. HD (ixlist (ixsome y)) = y /\ ~(ixsome y = ixnone)`,
  ASM_SIMP_TAC[TR_BASIC_IXOPTION_INJ; ixsome; ixlist; HD]);;

let RH_MASK_APPROX_CODE_FINITE = prove
 (`!k:A->bool. FINITE k ==> ?(enc:A->idx) dec. !x. x IN k ==> dec (enc x) = x`,
  GEN_TAC THEN REWRITE_TAC[FINITE_INDEX_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:A. Ixn (@i. i IN 1..CARD(k:A->bool) /\ f i = x)` THEN
  EXISTS_TAC `\j:idx. (f:num->A) (@n. Ixn n = j)` THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IDX_INJ] THEN
  SUBGOAL_THEN `?i. i IN 1..CARD(k:A->bool) /\ (f:num->A) i = x` MP_TAC THENL
   [ASM SET_TAC[]; DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]]);;

let RH_MASK_APPROX_SUP_CODE = prove
 (`!(enc:real^(2,1)finite_sum->idx) dec s (x:real^2).
        (!p. dec (enc p) = p) /\ FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_pl_finset_sup (IMAGE enc s) (\j. rh_pair_pl (dec j))) x =
            rh_pl_fun (rh_pl_finset_sup s rh_pair_pl) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; FINITE_IMAGE; IMAGE_EQ_EMPTY; GSYM IMAGE_o;
    o_DEF]);;

let RH_MASK_APPROX_CVX = prove
 (`!(k:A->bool) (f:A->pl) e.
        FINITE k /\ ~(k = {}) /\ (!i. i IN k ==> rh_pl_cvx (f i)) /\ &0 < e
        ==> ?M pi.
              rh_mask_valid M /\
              (!c. c IN ixoption (rh_mask_y M) ==> (pi:idx->A) c IN k) /\
              (!c x. c IN ixoption (rh_mask_y M)
                     ==> rh_pl_fun (f (pi c)) x - e <=
                         rh_pl_fun (rh_mask_clause M c) x) /\
              (!i x. i IN k
                     ==> rh_pl_fun (rh_mask_profile M) x < rh_pl_fun (f i) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MASK_APPROX_CODE_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `enck:A->idx` (X_CHOOSE_TAC `deck:idx->A`)) THEN
  X_CHOOSE_THEN `encp:real^(2,1)finite_sum->idx`
    (X_CHOOSE_TAC `decp:idx->real^(2,1)finite_sum`) RH_MASK_APPROX_PAIR_CODE THEN
  SUBGOAL_THEN
   `?pp:A->real^(2,1)finite_sum.
      !i. i IN k ==> rh_pl_le (rh_pair_pl (pp i)) (f i) /\
                     rh_pair_eval (pp i) (vec 0) = rh_pl_fun (f i) (vec 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
    ASM_MESON_TAC[RH_PL_CVX_EXISTS_PAIR_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ss:A->real^(2,1)finite_sum->bool.
      !i. i IN k ==> FINITE (ss i) /\ ~(ss i = {}) /\
                     rh_pl_sub (f i) (rh_pl_const e) =
                     rh_pl_finset_sup (ss i) rh_pair_pl`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM; GSYM SKOLEM_THM] THEN
    ASM_SMT_TAC[RH_PL_CVX_SUB_CONST; rh_pl_cvx];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:A. a IN k /\
          !i. i IN k ==> rh_pl_fun (f a) (vec 0) <= rh_pl_fun (f i) (vec 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (\i:A. rh_pl_fun (f i) (vec 0:real^2)) k` INF_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN k
          ==> (!q. q IN ss i ==> rh_pair_eval q x <= rh_pl_fun (f i) x - e) /\
              (?q. q IN (ss:A->real^(2,1)finite_sum->bool) i /\
                   rh_pair_eval q x = rh_pl_fun (f i) x - e)`
  (LABEL_TAC "facets") THENL
   [ASM_SMT_TAC[RH_PL_SUB_APPLY; RH_PL_CONST_APPLY; RH_PL_SUP_PRIME_APPLY;
     RH_PAIR_PL_APPLY; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = RhMask (IMAGE (enck:A->idx) k)
               (IMAGE (encp:real^(2,1)finite_sum->idx)
                      ((ss:A->real^(2,1)finite_sum->bool) a))
               (\y. IMAGE encp (ss ((deck:idx->A) y)))
               (\y. (pp:A->real^(2,1)finite_sum) (deck y) -
                     rh_pair_mk (vec 0) (e / &2))
               (\j. (decp:idx->real^(2,1)finite_sum) j)
               (\y j. (decp:idx->real^(2,1)finite_sum) j)` THEN
  SUBGOAL_THEN
   `rh_mask_y M = IMAGE (enck:A->idx) k /\
    rh_mask_i M = IMAGE (encp:real^(2,1)finite_sum->idx)
                        ((ss:A->real^(2,1)finite_sum->bool) a) /\
    (!y. rh_mask_j M y = IMAGE encp (ss ((deck:idx->A) y))) /\
    (!y. rh_mask_row M y = (pp:A->real^(2,1)finite_sum) (deck y) -
                           rh_pair_mk (vec 0) (e / &2)) /\
    (!j. rh_mask_head M j = (decp:idx->real^(2,1)finite_sum) j) /\
    (!y j. rh_mask_side M y j = (decp:idx->real^(2,1)finite_sum) j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    REWRITE_TAC[rh_mask_y; rh_mask_i; rh_mask_j; rh_mask_row; rh_mask_head;
                rh_mask_side];
    ALL_TAC] THEN
  EXISTS_TAC `M:rh_mask` THEN
  EXISTS_TAC `\c:idx. if c = ixnone then (a:A) else deck (HD (ixlist c))` THEN
  ASM_REWRITE_TAC[RH_MASK_IXOPTION_LEMMA] THEN
  SUBGOAL_THEN `rh_mask_valid M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_mask_valid] THEN
    ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; RH_PAIR_SUB_B;
      RH_PAIR_MK_PROJ; IN_IMAGE; RH_PAIR_APPLY_ZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_MASK_APPROX_HD_IXSOME; IN_IMAGE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RH_MASK_APPROX_HD_IXSOME; RH_MASK_CLAUSE_NONE;
                    RH_MASK_CLAUSE_SOME] THENL
     [ASM_REWRITE_TAC[rh_mask_head_profile] THEN
      ASM_SMT_TAC[RH_MASK_APPROX_SUP_CODE; RH_PL_SUB_APPLY; RH_PL_CONST_APPLY];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_IMAGE]) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "facets" (fun th -> MP_TAC(MATCH_MP
        (SPECL [`i:A`; `x:real^2`] th) (ASSUME `(i:A) IN k`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `q:real^(2,1)finite_sum` STRIP_ASSUME_TAC o
                 CONJUNCT2) THEN
      MP_TAC(ISPECL [`M:rh_mask`; `(enck:A->idx) i`;
                     `(encp:real^(2,1)finite_sum->idx) q`] RH_MASK_SIDE_LE) THEN
      ASM_SMT_TAC[IN_IMAGE; rh_pl_le; RH_PAIR_PL_APPLY]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:rh_mask`; `(enck:A->idx) i`] RH_MASK_PROFILE_LE_SIDE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[rh_pl_le] THEN DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN
  MATCH_MP_TAC(REAL_ARITH `b < c ==> a <= b ==> a < c`) THEN
  REWRITE_TAC[rh_mask_side_profile] THEN
  SUBGOAL_THEN `FINITE (ixoption (rh_mask_j M ((enck:A->idx) i))) /\
                ~(ixoption (rh_mask_j M (enck i)) = {})` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA; FINITE_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; RH_PAIR_PL_APPLY] THEN
  MP_TAC(ISPEC `IMAGE (\j. rh_pair_eval (rh_mask_side_facet M ((enck:A->idx) i) j)
                             (x:real^2))
                      (ixoption (rh_mask_j M (enck i)))` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  ASM_SMT_TAC[RH_MASK_IXOPTION_LEMMA; IN_IMAGE; RH_MASK_SIDE_FACET_NONE;
    RH_MASK_SIDE_FACET_SOME; RH_PAIR_SUB_APPLY; RH_PAIR_MK_APPLY; DOT_LZERO; rh_pl_le;
    RH_PAIR_PL_APPLY]]);;

let RH_MASK_EXISTS_APPROX = prove
 (`!(k:A->bool) (f:A->pl) e.
        FINITE k /\ ~(k = {}) /\ &0 < e
        ==> ?M pi.
              rh_mask_valid M /\
              (!c. c IN ixoption (rh_mask_y M) ==> (pi:idx->A) c IN k) /\
              (!c x. c IN ixoption (rh_mask_y M)
                     ==> rh_pl_fun (f (pi c)) x - e <=
                         rh_pl_fun (rh_mask_clause M c) x) /\
              (!i x. i IN k
                     ==> rh_pl_fun (rh_mask_profile M) x < rh_pl_fun (f i) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `i:A` (ISPEC `(f:A->pl) i` RH_PL_EXISTS_INF_PRIME_CVX)) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:A->pl->bool` (LABEL_TAC "ss")) THEN
  SUBGOAL_THEN
   `!i (x:real^2).
       (!g. g IN (ss:A->pl->bool) i ==> rh_pl_fun (f i) x <= rh_pl_fun g x) /\
       (?g. g IN ss i /\ rh_pl_fun (f i) x = rh_pl_fun g x)`
  (LABEL_TAC "inf") THENL
   [ASM_SMT_TAC[RH_PL_INF_PRIME_APPLY; INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
     IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{(i,g) | (i:A) IN k /\ g IN (ss:A->pl->bool) i}`;
                 `SND:A#pl->pl`; `e:real`] RH_MASK_APPROX_CVX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FORALL_IN_GSPEC; GSYM MEMBER_NOT_EMPTY;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:rh_mask` (X_CHOOSE_THEN `pp:idx->A#pl`
    STRIP_ASSUME_TAC)) THEN
  ASM_SMT_TAC[]);;

let RH_MASK_EXISTS_PROFILE = prove
 (`!(f:pl) e.
        &0 < e
        ==> ?M. rh_mask_valid M /\
                (!x. rh_pl_fun f x - e <= rh_pl_fun (rh_mask_profile M) x) /\
                (!x. rh_pl_fun (rh_mask_profile M) x < rh_pl_fun f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{0}`; `\i:num. (f:pl)`; `e:real`] RH_MASK_EXISTS_APPROX) THEN
  ASM_SMT_TAC[FINITE_SING; RH_MASK_IXOPTION_LEMMA;
    rh_mask_valid; rh_mask_profile; RH_PL_INF_PRIME_APPLY; RH_FIN_INF_EQ_INF_PRIME;
    RH_LE_FIN_INF_IFF]);;
