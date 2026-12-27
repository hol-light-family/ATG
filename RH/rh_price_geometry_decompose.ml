(* ========================================================================= *)
(* Support representations. Every nonnegative positively homogeneous convex  *)
(* PL function is the support of a cell (RH_PL_CVX_EXISTS_CELL); every       *)
(* nonnegative homogeneous PL function is a finite minimum of supports       *)
(* (RH_PL_HOMOG_EXISTS_CELL_INF_PRIME); and adding the support of a cell     *)
(* makes a homogeneous PL function convex (DC:                               *)
(* RH_PL_HOMOG_EXISTS_CVX_ADD_CELL).                                         *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_price_geometry_cell.ml and                 *)
(* RH/rh_pressure_pl_cvx.ml).                                                *)
(* - A cell is a set K:real^2->bool with rh_cell K, and its support is       *)
(*   rh_cell_support K; PL functions are the type pl; that f is convex,      *)
(*   homogeneous, nonnegative is rh_pl_cvx f, rh_pl_homog f,                 *)
(*   rh_pl_le rh_pl_zero f, and the sum of f and g is rh_pl_add f g.         *)
(* - A finite minimum of supports is rh_pl_finset_inf s rh_cell_support for  *)
(*   a FINITE nonempty set s of cells (sets satisfying rh_cell).             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_pressure_pl_cvx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PL_CVX_EXISTS_CELL = prove
 (`!f:pl. rh_pl_cvx f /\ rh_pl_homog f /\ rh_pl_le rh_pl_zero f
          ==> ?K:real^2->bool. rh_cell K /\ rh_cell_support K = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:pl` RH_PL_CVX_EXISTS_LIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_cell_hull (s:real^2->bool)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RH_CELL_HULL]; ALL_TAC] THEN
  MATCH_MP_TAC RH_PL_EXT THEN
  X_GEN_TAC `P:real^2` THEN
  SUBGOAL_THEN
   `!r. rh_pl_fun (rh_cell_support (rh_cell_hull s)) P <= r <=>
        rh_pl_fun (f:pl) P <= r`
  (fun th -> REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
              [REWRITE_TAC[th; REAL_LE_REFL]; REWRITE_TAC[GSYM th; REAL_LE_REFL]]) THEN
  X_GEN_TAC `r:real` THEN ASM_SIMP_TAC[RH_CELL_SUPPORT_HULL_LE] THEN
  SUBGOAL_THEN `&0 <= rh_pl_fun (f:pl) P` MP_TAC THENL
   [ASM_MESON_TAC[rh_pl_le; RH_PL_ZERO_APPLY]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `f:pl`
                          then SUBST1_TAC th else NO_TAC) THEN
  ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; REAL_SUP_LE_FINITE; FINITE_IMAGE;
               IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; RH_PAIR_PL_APPLY;
               RH_PAIR_MK_APPLY; REAL_ADD_RID] THEN
  DISCH_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sup (IMAGE (\i:real^2. i dot P) s)` THEN
  ASM_SIMP_TAC[REAL_SUP_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
               FORALL_IN_IMAGE]);;

let RH_PL_HOMOG_EXISTS_CELL_INF_PRIME = prove
 (`!f:pl. rh_pl_homog f /\ rh_pl_le rh_pl_zero f
          ==> ?s:(real^2->bool)->bool.
                 FINITE s /\ ~(s = {}) /\ (!K. K IN s ==> rh_cell K) /\
                 f = rh_pl_finset_inf s rh_cell_support`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:pl` RH_PL_HOMOG_EXISTS_INF_PRIME_CVX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:pl->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN t ==> ?K:real^2->bool. rh_cell K /\ rh_cell_support K = g`
  MP_TAC THENL
   [X_GEN_TAC `g:pl` THEN DISCH_TAC THEN MATCH_MP_TAC RH_PL_CVX_EXISTS_CELL THEN
    ASM_SIMP_TAC[rh_pl_le; RH_PL_ZERO_APPLY] THEN X_GEN_TAC `P:real^2` THEN
    TRANS_TAC REAL_LE_TRANS `rh_pl_fun f P` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[rh_pl_le; RH_PL_ZERO_APPLY]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `f:pl`
                            then SUBST1_TAC th else NO_TAC) THEN
    ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; REAL_INF_LE_FINITE; FINITE_IMAGE;
                 IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE] THEN
    ASM_MESON_TAC[REAL_LE_REFL];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `K:pl->real^2->bool`) THEN
    EXISTS_TAC `IMAGE (K:pl->real^2->bool) t` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `f:pl`
                            then SUBST1_TAC th else NO_TAC) THEN
    MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
    ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[]]);;

let RH_PL_HOMOG_EXISTS_CVX_ADD_CELL = prove
 (`!f:pl. rh_pl_homog f
          ==> ?K:real^2->bool.
                 rh_cell K /\ rh_pl_cvx (rh_pl_add f (rh_cell_support K))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:pl` RH_PL_HOMOG_EXISTS_CVX_ADD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:pl` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `g:pl` RH_PL_CVX_EXISTS_LIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
  SUBGOAL_THEN `?x:real^2. x IN s` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `rh_pl_sub g (rh_pair_pl (rh_pair_mk x (&0)))`
         RH_PL_CVX_EXISTS_CELL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_PL_CVX_SUB_PAIR THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RH_PL_HOMOG_SUB; RH_PAIR_HOMOG; RH_PAIR_MK_PROJ];
      REWRITE_TAC[rh_pl_le; RH_PL_ZERO_APPLY; RH_PL_SUB_APPLY;
                  REAL_SUB_LE] THEN
      X_GEN_TAC `P:real^2` THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `g:pl`
                              then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; REAL_LE_SUP_FINITE; FINITE_IMAGE;
                   IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE; RH_PAIR_PL_APPLY;
                   RH_PAIR_MK_APPLY] THEN
      ASM_MESON_TAC[REAL_LE_REFL]];
    DISCH_THEN(X_CHOOSE_THEN `K:real^2->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `K:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `rh_pl_add f (rh_pl_sub g (rh_pair_pl (rh_pair_mk x (&0)))) =
      rh_pl_sub (rh_pl_add f g) (rh_pair_pl (rh_pair_mk x (&0)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_SUB_APPLY] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RH_PL_CVX_SUB_PAIR THEN ASM_REWRITE_TAC[]]]);;
