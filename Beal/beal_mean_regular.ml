(* ========================================================================= *)
(* Regular means: a mean on a compact space can be replaced by one that      *)
(* agrees with it on the continuous functions and passes to the limit along  *)
(* decreasing families of continuous functions (the monotone convergence     *)
(* step with rear prices).                                                   *)
(*                                                                           *)
(*   beal_mean_regular top m       m passes to the limit along decreasing    *)
(*                                 families of continuous functions          *)
(*   BEAL_MEAN_BDD_OF_CONTINUOUS   a continuous function on a compact space  *)
(*                                 is bounded                                *)
(*   BEAL_MEAN_EXISTS_REGULAR      a regular mean in place of a given mean   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The space is a topology top:(X)topology of Multivariate/metric.ml; its  *)
(*   points are the set topspace top, and a mean on it is m with             *)
(*   beal_mean (topspace top) m. The topology is an explicit argument of     *)
(*   beal_mean_regular.                                                      *)
(* - A continuous real function is f with continuous_map (top,euclideanreal) *)
(*   f; the space is compact: compact_space top.                             *)
(* - The family is g:real->X->real; it is decreasing pointwise ON topspace   *)
(*   top; the limits are taken along at_posinfinity, with --->               *)
(*   (tendsto_real).                                                         *)
(* - All hypotheses for all x are for x in topspace top; bounded is          *)
(*   beal_mean_bdd (topspace top).                                           *)
(* Proof of BEAL_MEAN_EXISTS_REGULAR: BEAL_MEAN_SOLVE on the set of the      *)
(* limits of decreasing families with nonnegative means (the definition      *)
(* beal_mean_regular_set top m, with the lemmas BEAL_MEAN_REGULAR_SET,       *)
(* _SET_SINGLE, _SET_ADD); the witness (BEAL_MEAN_REGULAR_WITNESS) is the    *)
(* finite intersection property of the closed sets {x | --e <= g t x} of a   *)
(* compact space (COMPACT_SPACE_FIP and closed preimages under continuous    *)
(* maps, Multivariate/metric.ml).                                            *)
(* Inputs: Beal/beal_mean_basic.ml (beal_mean, beal_mean_bdd);               *)
(* Beal/beal_mean_solve.ml (BEAL_MEAN_SOLVE, for the proof); topologies of   *)
(* Multivariate/metric.ml.                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_mean_basic.ml";;
needs "Beal/beal_mean_solve.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_mean_regular = new_definition
 `beal_mean_regular (top:(X)topology) (m:(X->real)->real) <=>
    !g f. (!t. continuous_map (top,euclideanreal) (g t)) /\
          (!t t' x. t <= t' /\ x IN topspace top ==> g t' x <= g t x) /\
          beal_mean_bdd (topspace top) f /\
          (!x. x IN topspace top ==> ((\t. g t x) ---> f x) at_posinfinity)
          ==> ((\t. m (g t)) ---> m f) at_posinfinity`;;

let BEAL_MEAN_BDD_OF_CONTINUOUS = prove
 (`!(top:(X)topology) f.
        compact_space top /\ continuous_map (top,euclideanreal) f
        ==> beal_mean_bdd (topspace top) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`top:(X)topology`; `euclideanreal`; `f:X->real`;
                 `topspace top:X->bool`] IMAGE_COMPACT_IN) THEN
  ASM_SIMP_TAC[GSYM compact_space; COMPACT_IN_EUCLIDEANREAL;
    MBOUNDED_REAL_EUCLIDEAN_METRIC; real_bounded; FORALL_IN_IMAGE;
    beal_mean_bdd]);;

(* The set to which BEAL_MEAN_SOLVE is applied: the bounded limits of        *)
(* decreasing families of continuous functions with nonnegative means        *)
let beal_mean_regular_set = new_definition
 `beal_mean_regular_set (top:(X)topology) (m:(X->real)->real) =
    {f | beal_mean_bdd (topspace top) f /\
         ?g. (!t. continuous_map (top,euclideanreal) (g t)) /\
             (!t t' x. t <= t' /\ x IN topspace top ==> g t' x <= g t x) /\
             (!x. x IN topspace top
                  ==> ((\t. g t x) ---> f x) at_posinfinity) /\
             (!t:real. &0 <= m (g t))}`;;

let BEAL_MEAN_REGULAR_SET = prove
 (`!(top:(X)topology) m f.
        f IN beal_mean_regular_set top m <=>
        beal_mean_bdd (topspace top) f /\
        ?g. (!t. continuous_map (top,euclideanreal) (g t)) /\
            (!t t' x. t <= t' /\ x IN topspace top ==> g t' x <= g t x) /\
            (!x. x IN topspace top
                 ==> ((\t. g t x) ---> f x) at_posinfinity) /\
            (!t:real. &0 <= m (g t))`,
  REWRITE_TAC[beal_mean_regular_set; IN_ELIM_THM]);;

(* A continuous function with nonnegative mean is in the set *)
let BEAL_MEAN_REGULAR_SET_SINGLE = prove
 (`!(top:(X)topology) m f.
        compact_space top /\ continuous_map (top,euclideanreal) f /\
        &0 <= m f
        ==> f IN beal_mean_regular_set top m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_MEAN_REGULAR_SET;
    BEAL_MEAN_BDD_OF_CONTINUOUS] THEN
  EXISTS_TAC `(\t x. f x):real->X->real` THEN
  ASM_REWRITE_TAC[ETA_AX; REAL_LE_REFL; REALLIM_CONST]);;

(* The set is closed under addition *)
let BEAL_MEAN_REGULAR_SET_ADD = prove
 (`!(top:(X)topology) m f f'.
        beal_mean (topspace top) m /\
        f IN beal_mean_regular_set top m /\
        f' IN beal_mean_regular_set top m
        ==> (\x. f x + f' x) IN beal_mean_regular_set top m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_REGULAR_SET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:real->X->real` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g':real->X->real` STRIP_ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[BEAL_MEAN_BDD_ADD] THEN
  EXISTS_TAC `(\t x. g t x + g' t x):real->X->real` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ADD];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_MEAN_ADD]]);;

(* The witness: the finite intersection property of the closed sets          *)
(* {x | --e <= g t x} of the compact space                                   *)
let BEAL_MEAN_REGULAR_WITNESS = prove
 (`!(top:(X)topology) m g f e.
        compact_space top /\ beal_mean (topspace top) m /\
        (!t. continuous_map (top,euclideanreal) (g t)) /\
        (!t t' x. t <= t' /\ x IN topspace top ==> g t' x <= g t x) /\
        (!x. x IN topspace top ==> ((\t. g t x) ---> f x) at_posinfinity) /\
        (!t:real. &0 <= m (g t)) /\ &0 < e
        ==> ?x. x IN topspace top /\ &0 <= f x + e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `A = \t:real. {x:X | x IN topspace top /\ g t x IN {y | y >= --e}}` THEN
  SUBGOAL_THEN `!t:real. closed_in (top:(X)topology) (A t)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE; REAL_CLOSED_IN;
      REAL_CLOSED_HALFSPACE_GE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t t':real. t <= t' ==> (A t':X->bool) SUBSET A t`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "A" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:real. ~((A t:X->bool) = {})` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "A" THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`topspace top:X->bool`; `m:(X->real)->real`;
                   `(g:real->X->real) t`; `--e:real`] BEAL_MEAN_LE_CONST) THEN
    ASM_SMT_TAC[BEAL_MEAN_BDD_OF_CONTINUOUS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!V. FINITE V
        ==> V SUBSET IMAGE (A:real->X->bool) (:real)
            ==> ?t. A t SUBSET INTERS V`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[INTERS_0; SUBSET_UNIV; INSERT_SUBSET; INTERS_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`c:X->bool`; `V:(X->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t1:real` SUBST1_TAC)
      ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t2:real`) THEN
    EXISTS_TAC `max t1 t2:real` THEN REWRITE_TAC[SUBSET_INTER] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC;
      TRANS_TAC SUBSET_TRANS `(A:real->X->bool) t2` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (A:real->X->bool) (:real)` o
    GEN_REWRITE_RULE I [COMPACT_SPACE_FIP]) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTERS; FORALL_IN_IMAGE; IN_UNIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN
  EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `&0`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `--e <= x ==> &0 <= x + e`) THEN
  ASM_SMT_TAC[REALLIM_LBOUND; TRIVIAL_LIMIT_AT_POSINFINITY;
    EVENTUALLY_AT_POSINFINITY]);;

let BEAL_MEAN_EXISTS_REGULAR = prove
 (`!(top:(X)topology) m.
        compact_space top /\ beal_mean (topspace top) m
        ==> ?n. beal_mean (topspace top) n /\ beal_mean_regular top n /\
                !f. continuous_map (top,euclideanreal) f ==> n f = m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`topspace top:X->bool`;
                 `beal_mean_regular_set (top:(X)topology) m`]
    BEAL_MEAN_SOLVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_MEAN_REGULAR_SET_SINGLE; CONTINUOUS_MAP_REAL_CONST;
        BEAL_MEAN_CONST];
      ASM_SMT_TAC[BEAL_MEAN_REGULAR_SET_ADD];
      ASM_SMT_TAC[BEAL_MEAN_REGULAR_SET; BEAL_MEAN_REGULAR_WITNESS];
      SIMP_TAC[BEAL_MEAN_REGULAR_SET]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:(X->real)->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!f c. (m:(X->real)->real) (\x. f x - c) = m f - c) /\
    (!f c. (n:(X->real)->real) (\x. f x - c) = n f - c) /\
    (!f. (m:(X->real)->real) (\x. --(f x)) = --(m f)) /\
    (!f. (n:(X->real)->real) (\x. --(f x)) = --(n f))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[BEAL_MEAN_SUB; BEAL_MEAN_CONST;
     BEAL_MEAN_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:X->real. continuous_map (top,euclideanreal) f ==> m f <= n f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:X->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(\x. f x - m f):X->real` o check
     (fun th -> is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[BEAL_MEAN_REGULAR_SET_SINGLE; REAL_SUB_REFL; REAL_LE_REFL;
        CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_CONST];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:X->real. continuous_map (top,euclideanreal) f
                ==> (n:(X->real)->real) f = m f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_REAL_NEG];
    ALL_TAC] THEN
  EXISTS_TAC `n:(X->real)->real` THEN ASM_REWRITE_TAC[beal_mean_regular] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t:real. beal_mean_bdd (topspace top) ((g:real->X->real) t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_BDD_OF_CONTINUOUS]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:real. (n:(X->real)->real) f <= n ((g:real->X->real) t)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_MONO; REALLIM_UBOUND; TRIVIAL_LIMIT_AT_POSINFINITY;
      EVENTUALLY_AT_POSINFINITY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:real. s <= t
               ==> (n:(X->real)->real) ((g:real->X->real) t) <= n (g s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. (n:(X->real)->real) f < r ==> ?t:real. n ((g:real->X->real) t) < r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `?t:real. (n:(X->real)->real) ((g:real->X->real) t) < r` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; REAL_NOT_LT]) THEN
    SUBGOAL_THEN `(\x. f x - r) IN beal_mean_regular_set (top:(X)topology) m`
     (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th))
    THENL
     [REWRITE_TAC[BEAL_MEAN_REGULAR_SET] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_MEAN_BDD_SUB; BEAL_MEAN_BDD_CONST];
        ALL_TAC] THEN
      EXISTS_TAC `(\t x. g t x - r):real->X->real` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
        ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_REAL_CONST];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[REAL_ARITH `a - r <= b - r <=> a <= b`];
        ASM_SIMP_TAC[REALLIM_SUB; REALLIM_CONST];
        X_GEN_TAC `t:real` THEN ASM_REWRITE_TAC[REAL_SUB_LE; ETA_AX] THEN
        ASM_SMT_TAC[]];
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(n:(X->real)->real) f + e`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t0:real`) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `t0:real` THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t0:real`; `t:real`]) THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
