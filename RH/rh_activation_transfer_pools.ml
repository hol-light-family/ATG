(* ========================================================================= *)
(* Building pools of resolved signals. A step from a pool S to S' supports   *)
(* negation, addition and multiplication and resolution into the cells       *)
(* (with all partial sums) out of S; a pool is a finite set of signals       *)
(* tapped at the origin; a chain is an increasing sequence of pools with     *)
(* steps up to a depth d. Starting from a pool, cheap mask additions         *)
(* (paths) resolve any signal, any finite pool, and build chains of any      *)
(* depth.                                                                    *)
(*                                                                           *)
(*   rh_transfer_step r TT C H S S'      a step from S to S'                 *)
(*   RH_TRANSFER_STEP_EMBEDS             steps along an embedding of systems *)
(*   rh_transfer_pool r TT S             S is a pool                         *)
(*   RH_TRANSFER_POOL_EMBEDS, RH_TRANSFER_POOL_STEP                          *)
(*   rh_transfer_chain r TT C H d S pool   pool is a chain of depth d from S *)
(*   rh_transfer_chain_cons S pool, RH_TRANSFER_CHAIN_CONS                   *)
(*                                       a step in front of a chain          *)
(*   RH_TRANSFER_RESOLVE_ONE, RH_TRANSFER_RESOLVE_POOL,                      *)
(*   RH_TRANSFER_BUILD_CHAIN             paths that resolve a signal, a      *)
(*                                       finite pool, and build a chain      *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_wall.ml,                              *)
(* RH/rh_activation_gain_path.ml).                                           *)
(*  - A set of signals is a set of elements of idx->(idx->num)->R; that      *)
(*    the signals are in the signal ring rh_bose_signals r TT is the first   *)
(*    conjunct of rh_transfer_step (for S', S being a subset) and of         *)
(*    rh_transfer_pool. The partial sums in rh_transfer_step are over the    *)
(*    sets of subsets of C.                                                  *)
(*  - A chain is given by its sequence of pools (the argument pool) and      *)
(*    the predicate rh_transfer_chain (the start, the monotonicity, the      *)
(*    steps); that a chain exists is the existence of such a sequence. A     *)
(*    step in front of a chain is rh_transfer_chain_cons S pool with its     *)
(*    validity RH_TRANSFER_CHAIN_CONS.                                       *)
(*  - The image of S under a renaming is                                     *)
(*    IMAGE (rh_signal_rename r (rh_bose_l TT) e) S. The existentials over   *)
(*    systems and row maps are over UU:(R)rh_bose and e:idx->idx. That C is  *)
(*    not empty is ~(C = {}); cut arrangements as in                         *)
(*    RH/rh_activation_transfer_cell.ml (FINITE C, valid cuts).              *)
(*  - The typing of systems (rh_bose r TT) and of signals is explicit.       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_wall.ml";;
needs "RH/rh_activation_gain_path.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Steps and pools.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_step = new_definition
 `rh_transfer_step (r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool)
                   (H:real) (S:(idx->(idx->num)->R)->bool)
                   (S':(idx->(idx->num)->R)->bool) <=>
    S' SUBSET ring_carrier (rh_bose_signals r TT) /\
    S SUBSET S' /\
    (!x y. x IN S /\ y IN S
           ==> ring_neg (rh_bose_signals r TT) x IN S' /\
               ring_add (rh_bose_signals r TT) x y IN S' /\
               ring_mul (rh_bose_signals r TT) x y IN S') /\
    (!x. x IN S
         ==> ?u. rh_transfer_resolution r TT H C x u /\
                 !A. A SUBSET {s | s SUBSET C}
                     ==> ring_sum (rh_bose_signals r TT) A u IN S')`;;

let RH_TRANSFER_STEP_EMBEDS = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e C H S S'.
        FINITE C /\ rh_bose r TT /\ rh_bose r UU /\
        rh_bose_embeds r TT UU e /\ rh_transfer_step r TT C H S S'
        ==> rh_transfer_step r UU C H
              (IMAGE (rh_signal_rename r (rh_bose_l TT) e) S)
              (IMAGE (rh_signal_rename r (rh_bose_l TT) e) S')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_step] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_TRANSFER_CELL_RENAME_HOM) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RH_TRANSFER_CELL_RENAME_IN];
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
      FUN_IN_IMAGE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:idx->(idx->num)->R` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:idx->(idx->num)->R` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> try fst(dest_const t) =
                         "rh_transfer_resolution" with Failure _ -> false))
                         (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:((real^2#real)->bool)->idx->(idx->num)->R`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\s. rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose)) (e:idx->idx)
                      ((u:((real^2#real)->bool)->idx->(idx->num)->R) s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_TRANSFER_RESOLUTION_EMBEDS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `A:((real^2#real)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:((real^2#real)->bool)->idx->(idx->num)->R`;
      `A:((real^2#real)->bool)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (MATCH_MP RH_TRANSFER_CELL_RENAME_HOM
      (ASSUME `rh_bose_embeds (r:R ring) TT UU e`)))) THEN
    ASM_SMT_TAC[rh_transfer_resolution; o_DEF; FUN_IN_IMAGE; FINITE_SUBSET;
      FINITE_POWERSET]]);;

let rh_transfer_pool = new_definition
 `rh_transfer_pool (r:R ring) (TT:(R)rh_bose)
                   (S:(idx->(idx->num)->R)->bool) <=>
    S SUBSET ring_carrier (rh_bose_signals r TT) /\ FINITE S /\
    (!x. x IN S ==> rh_bose_taps r TT x (vec 0))`;;

let RH_TRANSFER_POOL_EMBEDS = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e S.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_transfer_pool r TT S
        ==> rh_transfer_pool r UU
              (IMAGE (rh_signal_rename r (rh_bose_l TT) e) S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_pool] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RH_TRANSFER_CELL_RENAME_IN;
    RH_BOSE_EMBEDS_TAPS_GEN]);;

let RH_TRANSFER_POOL_STEP = prove
 (`!(r:R ring) (TT:(R)rh_bose) C H S.
        FINITE C /\ rh_bose r TT /\ rh_transfer_pool r TT S /\
        (!x. x IN S ==> ?u. rh_transfer_resolution r TT H C x u)
        ==> ?S'. rh_transfer_pool r TT S' /\ rh_transfer_step r TT C H S S'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_pool; rh_transfer_step] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `U:(idx->(idx->num)->R)->((real^2#real)->bool)->idx->(idx->num)->R`) THEN
  SUBGOAL_THEN
   `!x s. x IN S /\ s SUBSET C
          ==> (U:(idx->(idx->num)->R)->((real^2#real)->bool)->idx->(idx->num)->R)
                x s IN ring_carrier (rh_bose_signals r TT) /\
              rh_bose_taps r TT (U x s) (vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_transfer_resolution; RH_TRANSFER_LOCALIZED_TAPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {s:(real^2#real)->bool | s SUBSET C}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET]; ALL_TAC] THEN
  EXISTS_TAC
   `S UNION IMAGE (ring_neg (rh_bose_signals r TT)) S UNION
    {ring_add (rh_bose_signals r TT) x y | x IN S /\ y IN S} UNION
    {ring_mul (rh_bose_signals r TT) x y | x IN S /\ y IN S} UNION
    {ring_sum (rh_bose_signals (r:R ring) TT) A
       ((U:(idx->(idx->num)->R)->((real^2#real)->bool)->idx->(idx->num)->R) x) |
     A IN {A | A SUBSET {s:(real^2#real)->bool | s SUBSET C}} /\ x IN S}` THEN
  SUBGOAL_THEN
   `S UNION IMAGE (ring_neg (rh_bose_signals r TT)) S UNION
    {ring_add (rh_bose_signals r TT) x y | x IN S /\ y IN S} UNION
    {ring_mul (rh_bose_signals r TT) x y | x IN S /\ y IN S} UNION
    {ring_sum (rh_bose_signals (r:R ring) TT) A
       ((U:(idx->(idx->num)->R)->((real^2#real)->bool)->idx->(idx->num)->R) x) |
     A IN {A | A SUBSET {s:(real^2#real)->bool | s SUBSET C}} /\ x IN S}
    SUBSET ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[RING_SUM; RING_NEG; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_PRODUCT_DEPENDENT; FINITE_POWERSET];
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:idx->(idx->num)->R` THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[RH_BOSE_TAPS_NEG];
      DISCH_THEN(X_CHOOSE_THEN `x:idx->(idx->num)->R` (X_CHOOSE_THEN
        `y:idx->(idx->num)->R` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_BOSE_TAPS_ADD_RULE THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:idx->(idx->num)->R` (X_CHOOSE_THEN
        `y:idx->(idx->num)->R` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM RH_BOSE_PAIR_MK_ZERO] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
      MATCH_MP_TAC RH_BOSE_TAPS_MUL_RULE THEN
      ASM_SIMP_TAC[RH_BOSE_PAIR_MK_ZERO];
      ASM_SMT_TAC[RH_BOSE_TAPS_SUM; FINITE_SUBSET]];
    ASM_SMT_TAC[];
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `x:idx->(idx->num)->R` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(U:(idx->(idx->num)->R)->((real^2#real)->bool)->idx->(idx->num)->R) x` THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Chains.                                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_chain = new_definition
 `rh_transfer_chain (r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool)
                    (H:real) (d:num) (S:(idx->(idx->num)->R)->bool)
                    (pool:num->(idx->(idx->num)->R)->bool) <=>
    pool 0 = S /\
    (!i j. i <= j ==> pool i SUBSET pool j) /\
    (!j. j < d ==> rh_transfer_step r TT C H (pool j) (pool (j + 1)))`;;

let rh_transfer_chain_cons = new_definition
 `rh_transfer_chain_cons (S:(idx->(idx->num)->R)->bool)
                         (pool:num->(idx->(idx->num)->R)->bool) =
    \j. if j = 0 then S else pool (j - 1)`;;

let RH_TRANSFER_CHAIN_CONS = prove
 (`!(r:R ring) (TT:(R)rh_bose) C H d S S' pool.
        rh_transfer_step r TT C H S S' /\ rh_transfer_chain r TT C H d S' pool
        ==> rh_transfer_chain r TT C H (d + 1) S
              (rh_transfer_chain_cons S pool)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_chain; rh_transfer_chain_cons] THEN
  ASM_SMT_TAC[rh_transfer_step]);;

(* ------------------------------------------------------------------------- *)
(* Building resolutions and chains by cheap paths.                           *)
(* ------------------------------------------------------------------------- *)

let RH_TRANSFER_RESOLVE_ONE = prove
 (`!(r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool) (H:real) (eps:real)
    (x:idx->(idx->num)->R).
        FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c) /\
        rh_bose r TT /\ &0 < H /\ &0 < eps /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_taps r TT x (vec 0)
        ==> ?UU e. rh_bose_path r TT UU e eps /\
                   ?u. rh_transfer_resolution r UU H C
                         (rh_signal_rename r (rh_bose_l TT) e x) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_WALL_MASK_EXISTS_CHEAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `W:rh_mask#(idx->((real^2#real)->bool))#(((real^2#real)->bool)->pl)`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rh_mask_valid (rh_transfer_wall_mask_m W) /\
    rh_pl_fun (rh_mask_profile (rh_transfer_wall_mask_m W)) (vec 0) < &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_transfer_wall_mask]; ALL_TAC] THEN
  ABBREV_TAC `M = rh_transfer_wall_mask_m W` THEN
  SUBGOAL_THEN
   `rh_bose_path (r:R ring) TT (rh_bose_mask r TT M x) ixinl eps`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL RH_BOSE_PATH_RULES))) THEN
    EXISTS_TAC `rh_pair_pl (vec 0)` THEN
    ASM_SIMP_TAC[RH_BOSE_READ_RULE_LEMMA; RH_PAIR_PL_ZERO; RH_PL_ZERO_APPLY;
                 REAL_SUB_RZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TRANSFER_WALL_MASK_RESOLVE; RH_BOSE_PATH_BOSE; RH_BOSE_EMBEDS_MASK;
    RH_BOSE_APPLIED_MASK; RH_TRANSFER_CELL_RENAME_IN; RH_BOSE_EMBEDS_TAPS_GEN]);;

let RH_TRANSFER_RESOLVE_POOL = prove
 (`!(r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool) (H:real) (eps:real)
    (S:(idx->(idx->num)->R)->bool).
        FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c) /\
        rh_bose r TT /\ &0 < H /\ &0 < eps /\
        FINITE S /\ S SUBSET ring_carrier (rh_bose_signals r TT) /\
        (!x. x IN S ==> rh_bose_taps r TT x (vec 0))
        ==> ?UU e. rh_bose_path r TT UU e eps /\
                   !y. y IN IMAGE (rh_signal_rename r (rh_bose_l TT) e) S
                       ==> ?u. rh_transfer_resolution r UU H C y u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `&0 < eps` THEN
  UNDISCH_TAC `S SUBSET ring_carrier (rh_bose_signals (r:R ring) TT)` THEN
  UNDISCH_TAC `!x. x IN S ==> rh_bose_taps (r:R ring) TT x (vec 0)` THEN
  SPEC_TAC(`eps:real`,`eps:real`) THEN
  UNDISCH_TAC `FINITE (S:(idx->(idx->num)->R)->bool)` THEN
  SPEC_TAC(`S:(idx->(idx->num)->R)->bool`,`S:(idx->(idx->num)->R)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`TT:(R)rh_bose`; `I:idx->idx`] THEN
    ASM_SMT_TAC[IMAGE_CLAUSES; RH_BOSE_PATH_RULES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT; INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `eps:real` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eps / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `UU:(R)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_bose (r:R ring) UU /\ rh_bose_embeds r TT UU e /\
                rh_bose_l UU = rh_bose_l (TT:(R)rh_bose)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_EMBEDS; RH_BOSE_PATH_L];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `UU:(R)rh_bose`; `C:(real^2#real)->bool`; `H:real`;
                 `eps / &2`;
                 `rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose))
                    (e:idx->idx) (x:idx->(idx->num)->R)`]
         RH_TRANSFER_RESOLVE_ONE) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_TRANSFER_CELL_RENAME_IN; RH_BOSE_EMBEDS_TAPS_GEN];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `VV:(R)rh_bose` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
      `u0:((real^2#real)->bool)->idx->(idx->num)->R`)))) THEN
  MAP_EVERY EXISTS_TAC [`VV:(R)rh_bose`; `(f:idx->idx) o (e:idx->idx)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_PATH_MONO THEN EXISTS_TAC `eps / &2 + eps / &2` THEN
    ASM_SMT_TAC[RH_BOSE_PATH_RULES];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_INSERT] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_rename (r:R ring) (rh_bose_l TT)
              ((f:idx->idx) o (e:idx->idx)) z =
            rh_signal_rename r (rh_bose_l TT) f
              (rh_signal_rename r (rh_bose_l TT) e z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RENAME_RENAME];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:idx->(idx->num)->R` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:idx->(idx->num)->R) IN ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose)) (e:idx->idx) z` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "IMAGE"
                               with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:((real^2#real)->bool)->idx->(idx->num)->R`) THEN
  EXISTS_TAC `\s. rh_signal_rename (r:R ring) (rh_bose_l (UU:(R)rh_bose))
                    (f:idx->idx)
                    ((u:((real^2#real)->bool)->idx->(idx->num)->R) s)` THEN
  SUBGOAL_THEN
   `rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose)) (f:idx->idx) =
    rh_signal_rename r (rh_bose_l (UU:(R)rh_bose)) f`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RH_TRANSFER_RESOLUTION_EMBEDS THEN ASM_SIMP_TAC[RH_BOSE_PATH_BOSE;
    RH_BOSE_PATH_EMBEDS]);;

let RH_TRANSFER_BUILD_CHAIN = prove
 (`!(r:R ring) (TT:(R)rh_bose) (C:(real^2#real)->bool) (H:real) (eps:real)
    (d:num) (S:(idx->(idx->num)->R)->bool).
        FINITE C /\ ~(C = {}) /\ (!c. c IN C ==> rh_transfer_cut c) /\
        rh_bose r TT /\ &0 < H /\ &0 < eps /\ rh_transfer_pool r TT S
        ==> ?UU e. rh_bose_path r TT UU e eps /\
                   ?pool. rh_transfer_chain r UU C H d
                            (IMAGE (rh_signal_rename r (rh_bose_l TT) e) S)
                            pool`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_transfer_pool (r:R ring) TT S` THEN
  UNDISCH_TAC `&0 < eps` THEN UNDISCH_TAC `rh_bose (r:R ring) TT` THEN
  SPEC_TAC(`S:(idx->(idx->num)->R)->bool`,`S:(idx->(idx->num)->R)->bool`) THEN
  SPEC_TAC(`eps:real`,`eps:real`) THEN
  SPEC_TAC(`TT:(R)rh_bose`,`TT:(R)rh_bose`) THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`TT:(R)rh_bose`; `I:idx->idx`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_PATH_RULES)) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `\j:num. IMAGE (rh_signal_rename (r:R ring)
                                (rh_bose_l (TT:(R)rh_bose)) I)
                              (S:(idx->(idx->num)->R)->bool)` THEN
    REWRITE_TAC[rh_transfer_chain; SUBSET_REFL; LT];
    ALL_TAC] THEN
  INTRO_TAC "!TT eps S" THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_transfer_pool]) THEN
  MP_TAC(ISPECL [`r:R ring`; `TT:(R)rh_bose`; `C:(real^2#real)->bool`; `H:real`;
                 `eps / &2`; `S:(idx->(idx->num)->R)->bool`]
         RH_TRANSFER_RESOLVE_POOL) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `UU:(R)rh_bose` (X_CHOOSE_THEN `e:idx->idx`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `rh_bose (r:R ring) UU /\ rh_bose_embeds r TT UU e /\
                rh_bose_l UU = rh_bose_l (TT:(R)rh_bose)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_EMBEDS; RH_BOSE_PATH_L];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `UU:(R)rh_bose`; `C:(real^2#real)->bool`; `H:real`;
                 `IMAGE (rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose))
                          (e:idx->idx))
                        (S:(idx->(idx->num)->R)->bool)`]
         RH_TRANSFER_POOL_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RH_TRANSFER_POOL_EMBEDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S':(idx->(idx->num)->R)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`UU:(R)rh_bose`; `eps / &2`;
                                `S':(idx->(idx->num)->R)->bool`]) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `VV:(R)rh_bose` (X_CHOOSE_THEN `f:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
      `pool:num->(idx->(idx->num)->R)->bool`)))) THEN
  MP_TAC(ISPECL [`r:R ring`; `UU:(R)rh_bose`; `VV:(R)rh_bose`; `f:idx->idx`;
                 `C:(real^2#real)->bool`; `H:real`;
                 `IMAGE (rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose))
                          (e:idx->idx))
                        (S:(idx->(idx->num)->R)->bool)`;
                 `S':(idx->(idx->num)->R)->bool`]
         RH_TRANSFER_STEP_EMBEDS) THEN
  ASM_SIMP_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_EMBEDS] THEN
  SUBGOAL_THEN
   `IMAGE (rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose)) (f:idx->idx))
      (IMAGE (rh_signal_rename r (rh_bose_l TT) (e:idx->idx)) S) =
    IMAGE (rh_signal_rename r (rh_bose_l TT) (f o e))
      (S:(idx->(idx->num)->R)->bool)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IMAGE_o; IMAGE_EQ; o_THM; RH_SIGNAL_RENAME_RENAME; rh_bose_signals];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`VV:(R)rh_bose`; `(f:idx->idx) o (e:idx->idx)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_PATH_MONO THEN EXISTS_TAC `eps / &2 + eps / &2` THEN
    ASM_SMT_TAC[RH_BOSE_PATH_RULES];
    ALL_TAC] THEN
  EXISTS_TAC `rh_transfer_chain_cons
     (IMAGE (rh_signal_rename (r:R ring) (rh_bose_l (TT:(R)rh_bose))
              ((f:idx->idx) o (e:idx->idx))) (S:(idx->(idx->num)->R)->bool))
     (pool:num->(idx->(idx->num)->R)->bool)` THEN
  ASM_SMT_TAC[ADD1; RH_TRANSFER_CHAIN_CONS]);;
