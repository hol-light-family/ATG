(* ========================================================================= *)
(* Convex PL functions (finite maxima of affine pairs), every PL function as *)
(* a difference of convex ones and as a finite minimum of convex ones,       *)
(* positive homogeneity, and recession (the PL function at infinity, each    *)
(* pair replaced by its linear part), which gives homogeneous versions of    *)
(* these decompositions.                                                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_pl_basic.ml).                                    *)
(*  - PL functions are the type pl (rh_pl_fun f is the function), pairs are  *)
(*    real^(2,1)finite_sum; convexity and positive homogeneity are rh_pl_cvx *)
(*    and rh_pl_homog; zero, constants, +, -, scalar multiples, max, min and *)
(*    the order are rh_pl_zero, rh_pl_const, rh_pl_add, rh_pl_sub,           *)
(*    rh_pl_smul, rh_pl_sup, rh_pl_inf and rh_pl_le; finite maxima and       *)
(*    minima are rh_pl_finset_sup and rh_pl_finset_inf over a FINITE         *)
(*    nonempty set (of any type).                                            *)
(*  - RH_PL_CVX_INDUCTION has a motive pl->bool and concludes for every f    *)
(*    with rh_pl_cvx f; the sup step may use rh_pl_cvx of both arguments.    *)
(*  - rh_pl_is_rec f g: the values rh_pl_fun (rh_pl_rescale f t) P tend to   *)
(*    rh_pl_fun g P as t tends to infinity (the real limit at_posinfinity).  *)
(*    The recession rh_pl_recession is defined by the choice operator. That  *)
(*    it is a lattice homomorphism is RH_PL_RECESSION_SUP and                *)
(*    RH_PL_RECESSION_INF, and for finite maxima and minima                  *)
(*    RH_PL_RECESSION_SUP_PRIME and RH_PL_RECESSION_INF_PRIME.               *)
(*  - RH_PL_EXISTS_INF_PRIME_CVX and RH_PL_HOMOG_EXISTS_INF_PRIME_CVX give a *)
(*    FINITE nonempty s:pl->bool with f = rh_pl_finset_inf s (\g. g);        *)
(*    RH_PL_CVX_EXISTS_LIN gives a FINITE nonempty set of sites              *)
(*    s:real^2->bool. The pair with the site x and the intercept 0 is        *)
(*    rh_pair_mk x (&0).                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 61 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_basic.ml";;
needs "RH/rh_pressure_pl_fin_sup.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Convex PL functions.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_PL_CVX_ZERO = prove
 (`rh_pl_cvx rh_pl_zero`,
  REWRITE_TAC[GSYM RH_PAIR_PL_ZERO; RH_PAIR_CVX]);;

let RH_PL_CVX_CONST = prove
 (`!a. rh_pl_cvx (rh_pl_const a)`,
  GEN_TAC THEN
  SUBGOAL_THEN `rh_pl_const a = rh_pair_pl (rh_pair_mk (vec 0) a)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_PL_EXT; RH_PL_CONST_APPLY; RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY;
     DOT_LZERO];
    REWRITE_TAC[RH_PAIR_CVX]]);;

let RH_PL_CVX_SUP_UNION_LEMMA = prove
 (`!(s:I->bool) t (f:I->pl).
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {})
        ==> rh_pl_finset_sup (s UNION t) f =
            rh_pl_sup (rh_pl_finset_sup s f) (rh_pl_finset_sup t f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  ASM_SIMP_TAC[RH_PL_SUP_PRIME_APPLY; FINITE_UNION; EMPTY_UNION; RH_PL_SUP_APPLY;
    GSYM REAL_LE_ANTISYM; REAL_SUP_LE_FINITE; REAL_LE_SUP_FINITE; FINITE_IMAGE;
    IMAGE_EQ_EMPTY; REAL_MAX_LE; REAL_LE_MAX; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
    IN_UNION] THEN
  MESON_TAC[REAL_LE_REFL]);;

let RH_PL_CVX_SUP = prove
 (`!f g:pl. rh_pl_cvx f /\ rh_pl_cvx g ==> rh_pl_cvx (rh_pl_sup f g)`,
  ASM_SMT_TAC[rh_pl_cvx; FINITE_UNION; RH_PL_CVX_SUP_UNION_LEMMA]);;

let RH_PL_CVX_SUP_PRIME = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> rh_pl_cvx (f i))
        ==> rh_pl_cvx (rh_pl_finset_sup s f)`,
  ASM_SMT_TAC[RH_PL_FIN_SUP_INDUCTION; RH_PL_CVX_SUP]);;

let RH_PL_CVX_SUP_PRIME_PL = prove
 (`!s:real^(2,1)finite_sum->bool.
        FINITE s /\ ~(s = {}) ==> rh_pl_cvx (rh_pl_finset_sup s rh_pair_pl)`,
  REWRITE_TAC[rh_pl_cvx] THEN MESON_TAC[]);;

let RH_PL_CVX_INDUCTION = prove
 (`!motive:pl->bool.
        (!p. motive (rh_pair_pl p)) /\
        (!f g. rh_pl_cvx f /\ rh_pl_cvx g /\ motive f /\ motive g
               ==> motive (rh_pl_sup f g))
        ==> !f. rh_pl_cvx f ==> motive f`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:pl` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [rh_pl_cvx] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\f:pl. rh_pl_cvx f /\ motive f`;
                 `s:real^(2,1)finite_sum->bool`; `rh_pair_pl`]
                RH_PL_FIN_SUP_INDUCTION) THEN
  ASM_SIMP_TAC[RH_PAIR_CVX; RH_PL_CVX_SUP]);;

let RH_PL_CVX_ADD_SUP_LEMMA = prove
 (`(!f g h:pl. rh_pl_add f (rh_pl_sup g h) =
               rh_pl_sup (rh_pl_add f g) (rh_pl_add f h)) /\
   (!f g h:pl. rh_pl_add (rh_pl_sup f g) h =
               rh_pl_sup (rh_pl_add f h) (rh_pl_add g h))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_PL_EXT THEN
  REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_SUP_APPLY] THEN REAL_ARITH_TAC);;

let RH_PL_CVX_ADD = prove
 (`!f g:pl. rh_pl_cvx f /\ rh_pl_cvx g ==> rh_pl_cvx (rh_pl_add f g)`,
  SUBGOAL_THEN `!f:pl. rh_pl_cvx f ==> !g. rh_pl_cvx g ==> rh_pl_cvx (rh_pl_add f g)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC RH_PL_CVX_INDUCTION THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_PL_CVX_INDUCTION THEN ASM_SMT_TAC[RH_PAIR_PL_ADD;
     RH_PAIR_CVX; RH_PL_CVX_ADD_SUP_LEMMA; RH_PL_CVX_SUP];
    SIMP_TAC[RH_PL_CVX_ADD_SUP_LEMMA; RH_PL_CVX_SUP]]);;

let RH_PL_CVX_SUB_PAIR = prove
 (`!(f:pl) p. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_sub f (rh_pair_pl p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_pl_sub f (rh_pair_pl p) = rh_pl_add f (rh_pair_pl (--p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PL_EXT THEN
    REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PAIR_PL_APPLY;
                RH_PAIR_NEG_APPLY] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RH_PL_CVX_ADD THEN ASM_REWRITE_TAC[RH_PAIR_CVX]]);;

let RH_PL_CVX_SUB_CONST = prove
 (`!(f:pl) a. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_sub f (rh_pl_const a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_pl_sub f (rh_pl_const a) = rh_pl_add f (rh_pl_const (--a))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_PL_EXT; RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_CONST_APPLY];
    MATCH_MP_TAC RH_PL_CVX_ADD THEN ASM_REWRITE_TAC[RH_PL_CVX_CONST]]);;

let RH_PL_CVX_SMUL = prove
 (`!(f:pl) a. rh_pl_cvx f /\ &0 <= a ==> rh_pl_cvx (rh_pl_smul a f)`,
  SUBGOAL_THEN `!a. &0 <= a ==> !f:pl. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_smul a f)`
  (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RH_PL_CVX_INDUCTION THEN
  REWRITE_TAC[GSYM RH_PAIR_PL_SMUL; RH_PAIR_CVX] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_pl_smul a (rh_pl_sup f g) =
                rh_pl_sup (rh_pl_smul a f) (rh_pl_smul a g)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PL_EXT THEN
    ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_IS_PL_MUL_MAX];
    MATCH_MP_TAC RH_PL_CVX_SUP THEN ASM_REWRITE_TAC[]]);;

let RH_PL_CVX_PRE_SCALE = prove
 (`!(f:pl) a. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_pre_scale f a)`,
  SUBGOAL_THEN `!a f:pl. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_pre_scale f a)`
  (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC RH_PL_CVX_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `p:real^(2,1)finite_sum` THEN
    SUBGOAL_THEN `rh_pl_pre_scale (rh_pair_pl p) a =
                  rh_pair_pl (rh_pair_mk (a % rh_pair_site p) (rh_pair_b p))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_PL_EXT; RH_PL_PRE_SCALE_APPLY; RH_PAIR_PL_APPLY;
       RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF; DOT_LMUL; DOT_RMUL];
      REWRITE_TAC[RH_PAIR_CVX]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `rh_pl_pre_scale (rh_pl_sup f g) a =
                  rh_pl_sup (rh_pl_pre_scale f a) (rh_pl_pre_scale g a)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_PRE_SCALE_APPLY; RH_PL_SUP_APPLY];
      MATCH_MP_TAC RH_PL_CVX_SUP THEN ASM_REWRITE_TAC[]]]);;

let RH_PL_CVX_RESCALE = prove
 (`!(f:pl) a. rh_pl_cvx f /\ &0 <= a ==> rh_pl_cvx (rh_pl_rescale f a)`,
  ASM_SMT_TAC[rh_pl_rescale; RH_PL_CVX_SMUL; RH_PL_CVX_PRE_SCALE; REAL_LE_INV]);;

let RH_PL_CVX_EXISTS_PAIR_LE = prove
 (`!(f:pl) (P:real^2).
        rh_pl_cvx f
        ==> ?p. rh_pl_le (rh_pair_pl p) f /\
                rh_pair_eval p P = rh_pl_fun f P`,
  ASM_SMT_TAC[rh_pl_cvx; SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE;
    RH_PL_LE_FIN_SUP; RH_PL_SUP_PRIME_APPLY; RH_PAIR_PL_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Convex decompositions.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PL_CVX_JOIN_LEMMA = prove
 (`!f g u v:pl.
        rh_pl_cvx u /\ rh_pl_cvx v /\
        rh_pl_cvx (rh_pl_add f u) /\ rh_pl_cvx (rh_pl_add g v)
        ==> rh_pl_cvx (rh_pl_add (rh_pl_sup f g) (rh_pl_add u v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_pl_add (rh_pl_sup f g) (rh_pl_add u v) =
    rh_pl_sup (rh_pl_add (rh_pl_add f u) v) (rh_pl_add (rh_pl_add g v) u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PL_EXT THEN
    REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_SUP_APPLY] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_PL_CVX_SUP; RH_PL_CVX_ADD]]);;

let RH_PL_EXISTS_CVX_ADD = prove
 (`!f:pl. ?g. rh_pl_cvx g /\ rh_pl_cvx (rh_pl_add f g)`,
  MATCH_MP_TAC RH_PL_INDUCTION THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:real^(2,1)finite_sum` THEN EXISTS_TAC `rh_pl_zero` THEN
    ASM_SMT_TAC[RH_PL_CVX_ZERO; RH_PL_EXT; RH_PL_ADD_APPLY; RH_PL_ZERO_APPLY;
      RH_PAIR_CVX];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:pl` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `v:pl` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `rh_pl_add u v` THEN
    ASM_SIMP_TAC[RH_PL_CVX_ADD; RH_PL_CVX_JOIN_LEMMA];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:pl` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `v:pl` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `rh_pl_add (rh_pl_sup f g) (rh_pl_add u v)` THEN
    ASM_SIMP_TAC[RH_PL_CVX_JOIN_LEMMA] THEN
    SUBGOAL_THEN
     `rh_pl_add (rh_pl_inf f g) (rh_pl_add (rh_pl_sup f g) (rh_pl_add u v)) =
      rh_pl_add (rh_pl_add f u) (rh_pl_add g v)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RH_PL_EXT THEN
      REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_SUP_APPLY; RH_PL_INF_APPLY] THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[RH_PL_CVX_ADD]]]);;

let RH_PL_EXISTS_CVX_SUB = prove
 (`!f:pl. ?g h. rh_pl_cvx g /\ rh_pl_cvx h /\ f = rh_pl_sub g h`,
  GEN_TAC THEN MP_TAC(SPEC `f:pl` RH_PL_EXISTS_CVX_ADD) THEN
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_SUB_APPLY; RH_PL_ADD_APPLY]);;

let RH_PL_CVX_INF_SUB_LEMMA = prove
 (`!(s:A->bool) (h:A->real) c.
        FINITE s /\ ~(s = {})
        ==> inf (IMAGE (\p. c - h p) s) = c - sup (IMAGE h s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM; REAL_LE_INF_FINITE;
    REAL_INF_LE_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
    EXISTS_IN_IMAGE; REAL_ARITH `c - x <= c - y <=> y <= x:real`] THEN
  ASM_SMT_TAC[SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

let RH_PL_EXISTS_INF_PRIME_CVX = prove
 (`!f:pl. ?s:pl->bool.
        FINITE s /\ ~(s = {}) /\ (!g. g IN s ==> rh_pl_cvx g) /\
        f = rh_pl_finset_inf s (\g. g)`,
  GEN_TAC THEN MP_TAC(SPEC `f:pl` RH_PL_EXISTS_CVX_SUB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `rh_pl_cvx h` THEN GEN_REWRITE_TAC LAND_CONV [rh_pl_cvx] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (\p. rh_pl_sub g (rh_pair_pl p))
                    (t:real^(2,1)finite_sum->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE;
               RH_PL_CVX_SUB_PAIR] THEN
  MATCH_MP_TAC RH_PL_EXT THEN X_GEN_TAC `P:real^2` THEN
  ASM_SIMP_TAC[RH_PL_INF_PRIME_APPLY; FINITE_IMAGE; IMAGE_EQ_EMPTY; RH_PL_SUB_APPLY;
    RH_PL_SUP_PRIME_APPLY; GSYM IMAGE_o; o_DEF; RH_PL_CVX_INF_SUB_LEMMA]);;

let RH_PL_INF_INDUCTION = prove
 (`!motive:pl->bool.
        (!f. rh_pl_cvx f ==> motive f) /\
        (!f g. motive f /\ motive g ==> motive (rh_pl_inf f g))
        ==> !f. motive f`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:pl` THEN
  MP_TAC(SPEC `f:pl` RH_PL_EXISTS_INF_PRIME_CVX) THEN
  ASM_SMT_TAC[RH_PL_FIN_INF_INDUCTION]);;

(* ------------------------------------------------------------------------- *)
(* Positive homogeneity.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PL_HOMOG_ZERO = prove
 (`rh_pl_homog rh_pl_zero`,
  REWRITE_TAC[rh_pl_homog; RH_PL_ZERO_APPLY; REAL_MUL_RZERO]);;

let RH_PL_HOMOG_ADD = prove
 (`!f g:pl. rh_pl_homog f /\ rh_pl_homog g ==> rh_pl_homog (rh_pl_add f g)`,
  SIMP_TAC[rh_pl_homog; RH_PL_ADD_APPLY; REAL_ADD_LDISTRIB]);;

let RH_PL_HOMOG_SUB = prove
 (`!f g:pl. rh_pl_homog f /\ rh_pl_homog g ==> rh_pl_homog (rh_pl_sub f g)`,
  SIMP_TAC[rh_pl_homog; RH_PL_SUB_APPLY; REAL_SUB_LDISTRIB]);;

let RH_PL_HOMOG_SMUL = prove
 (`!(f:pl) a. rh_pl_homog f ==> rh_pl_homog (rh_pl_smul a f)`,
  SIMP_TAC[rh_pl_homog; RH_PL_SMUL_APPLY] THEN REAL_ARITH_TAC);;

let RH_PL_HOMOG_SUP = prove
 (`!f g:pl. rh_pl_homog f /\ rh_pl_homog g ==> rh_pl_homog (rh_pl_sup f g)`,
  SIMP_TAC[rh_pl_homog; RH_PL_SUP_APPLY; RH_IS_PL_MUL_MAX]);;

let RH_PL_HOMOG_INF = prove
 (`!f g:pl. rh_pl_homog f /\ rh_pl_homog g ==> rh_pl_homog (rh_pl_inf f g)`,
  SIMP_TAC[rh_pl_homog; RH_PL_INF_APPLY; RH_IS_PL_MUL_MAX]);;

let RH_PL_HOMOG_RESCALE_EQ = prove
 (`!(f:pl) a. rh_pl_homog f /\ &0 < a ==> rh_pl_rescale f a = f`,
  REWRITE_TAC[rh_pl_homog] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PL_EXT THEN
  ASM_SIMP_TAC[RH_PL_RESCALE_APPLY; REAL_LT_IMP_LE] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD);;

let RH_PL_HOMOG_INF_PRIME = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {}) /\ (!i. i IN s ==> rh_pl_homog (f i))
        ==> rh_pl_homog (rh_pl_finset_inf s f)`,
  ASM_SMT_TAC[RH_PL_FIN_INF_INDUCTION; RH_PL_HOMOG_INF]);;

(* ------------------------------------------------------------------------- *)
(* Recession.                                                                *)
(* ------------------------------------------------------------------------- *)

let rh_pl_is_rec = new_definition
 `rh_pl_is_rec (f:pl) (g:pl) <=>
    !P. ((\t. rh_pl_fun (rh_pl_rescale f t) P) ---> rh_pl_fun g P)
        at_posinfinity`;;

let RH_PL_HOMOG_IS_REC = prove
 (`!f:pl. rh_pl_homog f ==> rh_pl_is_rec f f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_pl_is_rec] THEN X_GEN_TAC `P:real^2` THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t:real. rh_pl_fun f P` THEN REWRITE_TAC[REALLIM_CONST;
    EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  ASM_SMT_TAC[RH_PL_HOMOG_RESCALE_EQ]);;

let RH_PL_IS_REC_PAIR = prove
 (`!p:real^(2,1)finite_sum.
        rh_pl_is_rec (rh_pair_pl p)
                     (rh_pair_pl (rh_pair_mk (rh_pair_site p) (&0)))`,
  GEN_TAC THEN
  REWRITE_TAC[rh_pl_is_rec; RH_PL_RESCALE_APPLY; RH_PAIR_PL_APPLY;
              RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF; REAL_ADD_RID; DOT_RMUL] THEN
  X_GEN_TAC `P:real^2` THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `abs(rh_pair_b p) / e + &1` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= abs(rh_pair_b p) / e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t /\ abs(rh_pair_b p) / e < t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t * (rh_pair_site p dot P) + rh_pair_b p) / t - rh_pair_site p dot P =
    rh_pair_b p / t`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ]);;

let RH_PL_CVX_MAX_DIV_LEMMA = prove
 (`!x y t. &0 < t
           ==> max x y / t = max (x / t) (y / t) /\
               min x y / t = min (x / t) (y / t)`,
  ASM_SMT_TAC[real_max; real_min; REAL_LE_DIV2_EQ]);;

let RH_PL_IS_REC_SUP = prove
 (`!f g h k:pl.
        rh_pl_is_rec f g /\ rh_pl_is_rec h k
        ==> rh_pl_is_rec (rh_pl_sup f h) (rh_pl_sup g k)`,
  REWRITE_TAC[rh_pl_is_rec] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_PL_SUP_APPLY] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t. max (rh_pl_fun (rh_pl_rescale f t) P)
                      (rh_pl_fun (rh_pl_rescale h t) P)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
    ASM_SMT_TAC[RH_PL_RESCALE_APPLY; RH_PL_SUP_APPLY; RH_PL_CVX_MAX_DIV_LEMMA];
    MATCH_MP_TAC REALLIM_MAX THEN ASM_REWRITE_TAC[]]);;

let RH_PL_IS_REC_INF = prove
 (`!f g h k:pl.
        rh_pl_is_rec f g /\ rh_pl_is_rec h k
        ==> rh_pl_is_rec (rh_pl_inf f h) (rh_pl_inf g k)`,
  REWRITE_TAC[rh_pl_is_rec] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_PL_INF_APPLY] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t. min (rh_pl_fun (rh_pl_rescale f t) P)
                      (rh_pl_fun (rh_pl_rescale h t) P)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&1` THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_PL_RESCALE_APPLY; RH_PL_INF_APPLY; RH_PL_CVX_MAX_DIV_LEMMA];
    MATCH_MP_TAC REALLIM_MIN THEN ASM_REWRITE_TAC[]]);;

let RH_PL_EXISTS_IS_REC = prove
 (`!f:pl. ?g. rh_pl_is_rec f g`,
  MATCH_MP_TAC RH_PL_INDUCTION THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[RH_PL_IS_REC_PAIR];
    MESON_TAC[RH_PL_IS_REC_SUP];
    MESON_TAC[RH_PL_IS_REC_INF]]);;

let rh_pl_recession = new_definition
 `rh_pl_recession (f:pl) = @g. rh_pl_is_rec f g`;;

let RH_PL_IS_REC_RECESSION = prove
 (`!f:pl. rh_pl_is_rec f (rh_pl_recession f)`,
  ASM_SMT_TAC[rh_pl_recession; RH_PL_EXISTS_IS_REC]);;

let RH_PL_IS_REC_UNIQUE_LEMMA = prove
 (`!f g h:pl. rh_pl_is_rec f g /\ rh_pl_is_rec f h ==> g = h`,
  ASM_SMT_TAC[rh_pl_is_rec; RH_PL_EXT; REALLIM_UNIQUE;
    TRIVIAL_LIMIT_AT_POSINFINITY]);;

let RH_PL_IS_REC_RECESSION_EQ = prove
 (`!f g:pl. rh_pl_is_rec f g ==> rh_pl_recession f = g`,
  MESON_TAC[RH_PL_IS_REC_UNIQUE_LEMMA; RH_PL_IS_REC_RECESSION]);;

let RH_PL_HOMOG_RECESSION_EQ = prove
 (`!f:pl. rh_pl_homog f ==> rh_pl_recession f = f`,
  MESON_TAC[RH_PL_IS_REC_RECESSION_EQ; RH_PL_HOMOG_IS_REC]);;

let RH_PL_RECESSION_PAIR = prove
 (`!p:real^(2,1)finite_sum.
        rh_pl_recession (rh_pair_pl p) =
        rh_pair_pl (rh_pair_mk (rh_pair_site p) (&0))`,
  ASM_SMT_TAC[RH_PL_IS_REC_RECESSION_EQ; RH_PL_IS_REC_PAIR]);;

let RH_PL_RECESSION_SUP = prove
 (`!f g:pl.
        rh_pl_recession (rh_pl_sup f g) =
        rh_pl_sup (rh_pl_recession f) (rh_pl_recession g)`,
  ASM_SMT_TAC[RH_PL_IS_REC_RECESSION_EQ; RH_PL_IS_REC_SUP; RH_PL_IS_REC_RECESSION]);;

let RH_PL_RECESSION_INF = prove
 (`!f g:pl.
        rh_pl_recession (rh_pl_inf f g) =
        rh_pl_inf (rh_pl_recession f) (rh_pl_recession g)`,
  ASM_SMT_TAC[RH_PL_IS_REC_RECESSION_EQ; RH_PL_IS_REC_INF; RH_PL_IS_REC_RECESSION]);;

let RH_PL_RECESSION_ADD = prove
 (`!f g:pl.
        rh_pl_recession (rh_pl_add f g) =
        rh_pl_add (rh_pl_recession f) (rh_pl_recession g)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PL_IS_REC_RECESSION_EQ THEN
  MP_TAC(SPEC `f:pl` RH_PL_IS_REC_RECESSION) THEN
  MP_TAC(SPEC `g:pl` RH_PL_IS_REC_RECESSION) THEN
  ASM_SIMP_TAC[rh_pl_is_rec; RH_PL_RESCALE_APPLY; RH_PL_ADD_APPLY; real_div;
    REAL_ADD_RDISTRIB; REALLIM_ADD]);;

let RH_PL_RECESSION_SUP_PRIME = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {})
        ==> rh_pl_recession (rh_pl_finset_sup s f) =
            rh_pl_finset_sup s (\i. rh_pl_recession (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[RH_PL_FIN_SUP_SING_LEMMA;
    RH_PL_FIN_SUP_INSERT_LEMMA; RH_PL_RECESSION_SUP]);;

let RH_PL_RECESSION_INF_PRIME = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {})
        ==> rh_pl_recession (rh_pl_finset_inf s f) =
            rh_pl_finset_inf s (\i. rh_pl_recession (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[RH_PL_FIN_INF_SING_LEMMA;
    RH_PL_FIN_INF_INSERT_LEMMA; RH_PL_RECESSION_INF]);;

let RH_PL_HOMOG_RECESSION = prove
 (`!f:pl. rh_pl_homog (rh_pl_recession f)`,
  MATCH_MP_TAC RH_PL_INDUCTION THEN
  SIMP_TAC[RH_PL_RECESSION_PAIR; RH_PL_RECESSION_SUP; RH_PL_RECESSION_INF;
           RH_PL_HOMOG_SUP; RH_PL_HOMOG_INF; RH_PAIR_HOMOG; RH_PAIR_MK_PROJ]);;

let RH_PL_CVX_RECESSION = prove
 (`!f:pl. rh_pl_cvx f ==> rh_pl_cvx (rh_pl_recession f)`,
  MATCH_MP_TAC RH_PL_CVX_INDUCTION THEN
  SIMP_TAC[RH_PL_RECESSION_PAIR; RH_PL_RECESSION_SUP; RH_PL_CVX_SUP;
           RH_PAIR_CVX]);;

(* ------------------------------------------------------------------------- *)
(* Homogeneous decompositions.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_PL_CVX_IMAGE_LEMMA = prove
 (`(!(s:A->bool) (g:A->B) (h:B->pl).
        rh_pl_finset_sup (IMAGE g s) h = rh_pl_finset_sup s (\x. h (g x))) /\
   (!(s:A->bool) (g:A->B) (h:B->pl).
        rh_pl_finset_inf (IMAGE g s) h = rh_pl_finset_inf s (\x. h (g x)))`,
  REWRITE_TAC[rh_pl_finset_sup; rh_pl_finset_inf; GSYM IMAGE_o; o_DEF]);;

let RH_PL_HOMOG_EXISTS_CVX_ADD = prove
 (`!f:pl. rh_pl_homog f
          ==> ?g. rh_pl_cvx g /\ rh_pl_homog g /\ rh_pl_cvx (rh_pl_add f g)`,
  ASM_SMT_TAC[RH_PL_EXISTS_CVX_ADD; RH_PL_CVX_RECESSION; RH_PL_HOMOG_RECESSION;
    RH_PL_RECESSION_ADD; RH_PL_HOMOG_RECESSION_EQ]);;

let RH_PL_CVX_EXISTS_LIN = prove
 (`!f:pl. rh_pl_cvx f /\ rh_pl_homog f
          ==> ?s:real^2->bool.
                 FINITE s /\ ~(s = {}) /\
                 f = rh_pl_finset_sup s (\x. rh_pair_pl (rh_pair_mk x (&0)))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[rh_pl_cvx] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^(2,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE rh_pair_site (t:real^(2,1)finite_sum->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  TRANS_TAC EQ_TRANS `rh_pl_recession f` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RH_PL_HOMOG_RECESSION_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PL_RECESSION_SUP_PRIME; RH_PL_RECESSION_PAIR;
    RH_PL_CVX_IMAGE_LEMMA]);;

let RH_PL_HOMOG_EXISTS_INF_PRIME_CVX = prove
 (`!f:pl. rh_pl_homog f
          ==> ?s:pl->bool.
                 FINITE s /\ ~(s = {}) /\
                 (!g. g IN s ==> rh_pl_cvx g /\ rh_pl_homog g) /\
                 f = rh_pl_finset_inf s (\g. g)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `f:pl` RH_PL_EXISTS_INF_PRIME_CVX) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:pl->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE rh_pl_recession s` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY];
    ASM_SIMP_TAC[FORALL_IN_IMAGE; RH_PL_CVX_RECESSION; RH_PL_HOMOG_RECESSION];
    ASM_SMT_TAC[RH_PL_HOMOG_RECESSION_EQ; RH_PL_RECESSION_INF_PRIME;
      RH_PL_CVX_IMAGE_LEMMA]]);;
