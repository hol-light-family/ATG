(* ========================================================================= *)
(* Filling a deficit on a momentum shell. PL probe profiles dominating an    *)
(* affine read on one shell (with a strict margin), tapered to zero          *)
(* outside a small neighbourhood; their integrated deficits converge to      *)
(* the shell deficit (RH_PROBES_LE_SHELL_OF_LE_PROBE; used for part (4) of   *)
(* the theorem on the probe rules of the ERH paper).                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Measures (as in RH/rh_angular_defs.ml) are integration data. The       *)
(*    measure is given by a density w (nonnegative, measurable) with         *)
(*    respect to Lebesgue measure on real^2: integrability and the integral  *)
(*    of f against it are rh_probes_density_integrable w f and               *)
(*    rh_probes_density_integral w f (0 when not integrable). That the       *)
(*    complements of the neighbourhoods of the origin have finite mass is:   *)
(*    w is absolutely integrable on every set e <= norm X (e > 0). For the   *)
(*    radial measure of RH/rh_angular_defs.ml (density inv(2 norm(x)^3)),    *)
(*    the measure of the only user                                           *)
(*    (RH/rh_reflection_probes_comparison_main.ml), the statement is the     *)
(*    corollary RH_PROBES_LE_SHELL_OF_LE_PROBE_RADIAL.                       *)
(*  - The integral over the shell 1 <= rho X <= q integrates the integrand   *)
(*    times the indicator of the shell.                                      *)
(*  - PL functions: RH/rh_pressure_pl_basic.ml; the cover is rh_frob_cover   *)
(*    of RH/rh_reflection_frob_read_cover.ml; f >= 0 is pointwise; that f    *)
(*    vanishes near 0 is: on some open ball around vec 0; that g is          *)
(*    measurable is (\X. lift(g X)) measurable_on (:real^2).                 *)
(*  - The lemmas RH_PROBES_EXISTS_BOUND, RH_PROBES_EXISTS_ON_SHELL and       *)
(*    RH_PROBES_TAPER_... are internal.                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_basic.ml";;
needs "RH/rh_reflection_frob_read_cover.ml";;
needs "RH/rh_angular_defs.ml";;
needs "RH/rh_angular_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Measures with a density on the plane.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_probes_density_integrable = new_definition
 `rh_probes_density_integrable (w:real^2->real) (u:real^2->real) <=>
    (\X. lift(w X * u X)) absolutely_integrable_on (:real^2)`;;

let rh_probes_density_integral = new_definition
 `rh_probes_density_integral (w:real^2->real) (u:real^2->real) =
    if rh_probes_density_integrable w u
    then drop(integral (:real^2) (\X. lift(w X * u X)))
    else &0`;;

(* ------------------------------------------------------------------------- *)
(* The deficit limit principle.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_PL_CONTINUOUS = prove
 (`!f:pl. (\X. lift(rh_pl_fun f X)) continuous_on (:real^2)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
    RH_PL_CONTINUOUS; o_DEF]);;

let RH_PROBES_PL_MEASURABLE = prove
 (`!f:pl. (\X. lift(rh_pl_fun f X)) measurable_on (:real^2)`,
  SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; RH_PROBES_PL_CONTINUOUS]);;

let RH_PROBES_MEASURABLE_LIFT_MAX = prove
 (`!(f:real^2->real) g s.
        (\x. lift(f x)) measurable_on s /\ (\x. lift(g x)) measurable_on s
        ==> (\x. lift(max (f x) (g x))) measurable_on s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MEASURABLE_ON_MAX) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[FUN_EQ_THM; CART_EQ; LAMBDA_BETA; DIMINDEX_1; FORALL_1; GSYM drop;
    LIFT_DROP]);;

let RH_PROBES_HOMOG_APPLY = prove
 (`!(rho:pl) a P.
        rh_pl_homog rho /\ &0 <= a ==> rh_pl_fun rho (a % P) = a * rh_pl_fun rho P`,
  SIMP_TAC[rh_pl_homog]);;

let RH_PROBES_HOMOG_ZERO = prove
 (`!rho:pl. rh_pl_homog rho ==> rh_pl_fun rho (vec 0) = &0`,
  ASM_SMT_TAC[RH_PROBES_HOMOG_APPLY; VECTOR_MUL_LZERO]);;

let RH_PROBES_EXISTS_BOUND = prove
 (`!(rho:pl) v.
        rh_pl_homog rho /\ (!X. ~(X = vec 0) ==> &0 < rh_pl_fun rho X)
        ==> ?C. &0 < C /\ !X. v dot X <= C * rh_pl_fun rho X`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_pl_fun rho`; `sphere(vec 0:real^2,&1)`]
    CONTINUOUS_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPACT_SPHERE; SPHERE_EQ_EMPTY; CONTINUOUS_ON_SUBSET; o_DEF;
      RH_PROBES_PL_CONTINUOUS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_SPHERE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `X0:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < rh_pl_fun rho X0` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_0];
    ALL_TAC] THEN
  ABBREV_TAC `m = rh_pl_fun rho X0` THEN
  EXISTS_TAC `norm(v:real^2) / m + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < x + &1`) THEN
    ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `X:real^2` THEN ASM_CASES_TAC `X:real^2 = vec 0` THENL
   [ASM_SIMP_TAC[RH_PROBES_HOMOG_ZERO; DOT_RZERO] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m * norm(X:real^2) <= rh_pl_fun rho X` ASSUME_TAC THENL
   [ASM_SMT_TAC[NORM_MUL; REAL_ABS_INV; REAL_MUL_LINV; RH_PROBES_HOMOG_APPLY; real_div;
     REAL_LE_RDIV_EQ; NORM_POS_LT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm(v:real^2) * norm(X:real^2)` THEN
  REWRITE_TAC[NORM_CAUCHY_SCHWARZ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(v:real^2) / m * rh_pl_fun rho X` THEN ASM_SMT_TAC[real_div;
    REAL_MUL_ASSOC; REAL_LE_LMUL; NORM_POS_LE; REAL_LE_RDIV_EQ]);;

let RH_PROBES_EXISTS_ON_SHELL = prove
 (`!(rho:pl) q X.
        rh_pl_homog rho /\ 1 < q /\ &1 <= rh_pl_fun rho X
        ==> ?n. &1 <= rh_pl_fun rho (inv(&q pow n) % X) /\
                rh_pl_fun rho (inv(&q pow n) % X) <= &q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < &q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`&q:real`; `rh_pl_fun rho X`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_CASES_TAC `N = 0` THENL
   [ASM_SMT_TAC[real_pow];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N - 1`) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> N - 1 < N`; REAL_NOT_LT] THEN
  DISCH_TAC THEN EXISTS_TAC `N - 1` THEN
  SUBGOAL_THEN `&0 < &q pow (N - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PROBES_HOMOG_APPLY; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
    REAL_ARITH `inv a * b = b * inv a`; GSYM real_div; REAL_LE_RDIV_EQ;
    REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  ASM_SMT_TAC[real_pow]);;

let RH_PROBES_TAPER_LE = prove
 (`!M q n x y.
        &0 <= M
        ==> max (&0) (min (M - (&2 * M + &n) * max (&0) (max (&1 - y) (y - &q)))
                          (x + &1 / (&n + &1))) <= M`,
  ASM_SMT_TAC[REAL_LE_MUL]);;

let RH_PROBES_TAPER_INSIDE = prove
 (`!M q n x y.
        &1 <= y /\ y <= &q /\ x <= M - &1
        ==> max (&0) (min (M - (&2 * M + &n) * max (&0) (max (&1 - y) (y - &q)))
                          (x + &1 / (&n + &1))) =
            max (&0) (x + &1 / (&n + &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `max (&0) (max (&1 - y) (y - &q)) = &0` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (&n + &1) <= &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SPEC_TAC(`&1 / (&n + &1)`,`c:real`) THEN ASM_REAL_ARITH_TAC);;

let RH_PROBES_TAPER_SMALL = prove
 (`!M q n x y.
        &0 <= M /\ y <= &1 / &2
        ==> max (&0) (min (M - (&2 * M + &n) * max (&0) (max (&1 - y) (y - &q)))
                          (x + &1 / (&n + &1))) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `M <= (&2 * M + &n) * max (&0) (max (&1 - y) (y - &q))`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&2 * M + &n) * (&1 / &2)` THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_TAPER_OUTSIDE = prove
 (`!M q x y.
        &0 <= M /\ ~(&1 <= y /\ y <= &q)
        ==> ?N. !n. N <= n
                    ==> max (&0) (min (M - (&2 * M + &n) *
                                          max (&0) (max (&1 - y) (y - &q)))
                                      (x + &1 / (&n + &1))) = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = max (&0) (max (&1 - y) (y - &q))` THEN
  MP_TAC(SPEC `M / d` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `M <= (&2 * M + &n) * d` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_PROBES_LE_SHELL_OF_LE_PROBE = prove
 (`!q (rho:pl) (w:real^2->real) (v:real^2) (g:real^2->real) s t k.
        1 < q /\ rh_pl_homog rho /\
        (!X. ~(X = vec 0) ==> &0 < rh_pl_fun rho X) /\
        (!X. &0 <= w X) /\ (\X. lift(w X)) measurable_on (:real^2) /\
        (!e. &0 < e
             ==> (\X. lift(w X)) absolutely_integrable_on {X | e <= norm X}) /\
        (!X. &0 <= g X) /\ (\X. lift(g X)) measurable_on (:real^2) /\
        (!f:pl. (!X. &0 <= rh_pl_fun f X) /\
                (?e. &0 < e /\ !X. norm X < e ==> rh_pl_fun f X = &0) /\
                (?M. !X. rh_pl_fun f X <= M)
                ==> !d A. &0 < d /\ &0 < A /\
                          rh_frob_cover q (\X. rh_pl_fun f X - d) v A
                          ==> s <= t + k * rh_probes_density_integral w
                                    (\X. max (&0) (rh_pl_fun f X - g X)))
        ==> s <= t + k * rh_probes_density_integral w
                  (\X. if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                       then max (&0) (v dot X - g X) else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROBES_EXISTS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `M = C * &q + &1` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q ==> v dot X <= M - &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `rho:pl` RH_PL_EXISTS_LIPSCHITZ) THEN
  DISCH_THEN(X_CHOOSE_THEN `lip_r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!X:real^2. rh_pl_fun rho X <= (lip_r + &1) * norm X` ASSUME_TAC THENL
   [X_GEN_TAC `X:real^2` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`X:real^2`; `vec 0:real^2`]) THEN
    ASM_SMT_TAC[RH_PROBES_HOMOG_ZERO; VECTOR_SUB_RZERO; NORM_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `e = inv(&2 * (lip_r + &1))` THEN
  SUBGOAL_THEN
   `&0 < e /\ !X:real^2. norm X < e ==> rh_pl_fun rho X <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(lip_r + &1) * norm(X:real^2)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(lip_r + &1) * inv(&2 * (lip_r + &1))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL];
      REWRITE_TAC[REAL_INV_MUL] THEN
      SUBGOAL_THEN `~(lip_r + &1 = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  ABBREV_TAC `fn = \n:num. rh_pl_sup rh_pl_zero
      (rh_pl_inf (rh_pl_sub (rh_pl_const M)
                    (rh_pl_smul (&2 * M + &n)
                       (rh_pl_sup rh_pl_zero
                          (rh_pl_sup (rh_pl_sub (rh_pl_const (&1)) rho)
                                     (rh_pl_sub rho (rh_pl_const (&q)))))))
                 (rh_pair_pl (rh_pair_mk v (&1 / (&n + &1)))))` THEN
  SUBGOAL_THEN
   `!n X. rh_pl_fun ((fn:num->pl) n) X =
          max (&0) (min (M - (&2 * M + &n) *
                         max (&0) (max (&1 - rh_pl_fun rho X)
                                       (rh_pl_fun rho X - &q)))
                        (v dot X + &1 / (&n + &1)))`
  (LABEL_TAC "fa") THENL
   [EXPAND_TAC "fn" THEN
    REWRITE_TAC[RH_PL_SUP_APPLY; RH_PL_INF_APPLY; RH_PL_SUB_APPLY;
                RH_PL_SMUL_APPLY; RH_PL_CONST_APPLY; RH_PL_ZERO_APPLY;
                RH_PAIR_PL_APPLY; RH_PAIR_MK_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. s <= t + k * rh_probes_density_integral w
                     (\X. max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(fn:num->pl) n`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
        EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[RH_PROBES_TAPER_SMALL];
        EXISTS_TAC `M:real` THEN ASM_SIMP_TAC[RH_PROBES_TAPER_LE]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`&1 / (&n + &1)`; `C:real`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[rh_frob_cover] THEN X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rho:pl`; `q:num`; `P:real^2`] RH_PROBES_EXISTS_ON_SHELL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `C * &1 < C * rh_pl_fun rho P` MP_TAC THENL
       [ASM_MESON_TAC[REAL_LTE_TRANS; REAL_MUL_RID];
        ASM_SIMP_TAC[REAL_LT_LMUL_EQ] THEN REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[RH_PROBES_TAPER_INSIDE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n X. &0 <= rh_pl_fun ((fn:num->pl) n) X) /\
    (!n X. rh_pl_fun ((fn:num->pl) n) X <= M) /\
    (!n X. norm(X:real^2) < e ==> rh_pl_fun ((fn:num->pl) n) X = &0) /\
    (!n X. &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
           ==> rh_pl_fun ((fn:num->pl) n) X = max (&0) (v dot X + &1 / (&n + &1))) /\
    (!X. ~(&1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q)
         ==> ?N. !n. N <= n ==> rh_pl_fun ((fn:num->pl) n) X = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MAX; REAL_LE_REFL; RH_PROBES_TAPER_LE; RH_PROBES_TAPER_SMALL;
      RH_PROBES_TAPER_INSIDE; RH_PROBES_TAPER_OUTSIDE];
    ALL_TAC] THEN
  REMOVE_THEN "fa" (K ALL_TAC) THEN
  ABBREV_TAC `h = \X:real^2. if X IN {X:real^2 | e <= norm X}
                              then lift(M * w X) else vec 0` THEN
  SUBGOAL_THEN `(h:real^2->real^1) integrable_on (:real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[INTEGRABLE_RESTRICT_UNIV; LIFT_CMUL;
      INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (\X. lift(w X * max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X)))
        measurable_on (:real^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURABLE_ON_LIFT_MUL; RH_PROBES_MEASURABLE_LIFT_MAX;
      MEASURABLE_ON_CONST; LIFT_SUB; MEASURABLE_ON_SUB; RH_PROBES_PL_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n X. norm(lift(w X * max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X))) <=
          drop((h:real^2->real^1) X)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "h" THEN REWRITE_TAC[IN_ELIM_THM; NORM_LIFT] THEN
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[LIFT_DROP; REAL_LE_MUL; REAL_LE_LMUL];
      ASM_SIMP_TAC[DROP_VEC; GSYM REAL_NOT_LE;
        REAL_ARITH `&0 <= g ==> max (&0) (&0 - g) = &0`; REAL_MUL_RZERO; REAL_ABS_0;
        REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. ((\n. lift(w X * max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X))) -->
         lift(w X * (if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                     then max (&0) (v dot X - g X) else &0))) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:real^2` THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[LIM_SEQUENTIALLY; DIST_LIFT] THEN
      X_GEN_TAC `d:real` THEN DISCH_TAC THEN
      MP_TAC(SPEC `w(X:real^2) / d` REAL_ARCH_SIMPLE) THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LET_TRANS `w(X:real^2) * (&1 / (&n + &1))` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL;
          REAL_ARITH `&0 <= x ==> abs x = x`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[REAL_LE_DIV];
        REWRITE_TAC[real_div; REAL_MUL_LID] THEN REWRITE_TAC[GSYM real_div] THEN
        SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < &n + &1`] THEN
        UNDISCH_TAC `w(X:real^2) / d <= &N` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `&N * d <= &n * d` MP_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_OF_NUM_LE; REAL_LT_IMP_LE];
          ALL_TAC] THEN
        ASM_REAL_ARITH_TAC];
      FIRST_ASSUM(MP_TAC o C MATCH_MP
        (ASSUME `~(&1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q)`)) THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `d:real` THEN DISCH_TAC THEN
      EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= g ==> max (&0) (&0 - g) = &0`; DIST_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n X. lift(w X * max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X))`;
    `\X. lift(w X * (if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                     then max (&0) (v dot X - g X) else &0))`;
    `h:real^2->real^1`; `(:real^2)`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `h:real^2->real^1` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!n. rh_probes_density_integral w
          (\X. max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X)) =
        drop(integral (:real^2)
          (\X. lift(w X * max (&0) (rh_pl_fun (fn n) X - g X))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SMT_TAC[rh_probes_density_integral; rh_probes_density_integrable;
      MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_probes_density_integral w
      (\X. if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
           then max (&0) (v dot X - g X) else &0) =
    drop(integral (:real^2)
      (\X. lift(w X * (if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                       then max (&0) (v dot X - g X) else &0))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_probes_density_integral; rh_probes_density_integrable] THEN
    SUBGOAL_THEN
     `(\X. lift(w X * (if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                       then max (&0) (v dot X - g X) else &0)))
      absolutely_integrable_on (:real^2)`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN ASM_REWRITE_TAC[DIMINDEX_1;
      ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[drop; LIFT_DROP; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!I:real^1. t + k * drop I = drop(lift t + k % I)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_LBOUND) THEN
  EXISTS_TAC
   `\n. lift t + k % integral (:real^2)
          (\X. lift(w X * max (&0) (rh_pl_fun ((fn:num->pl) n) X - g X)))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIM_ADD; LIM_CONST; LIM_CMUL];
    ASM_SMT_TAC[ALWAYS_EVENTUALLY; DROP_ADD; DROP_CMUL; LIFT_DROP]]);;

let RH_PROBES_RADIAL_OUTSIDE = prove
 (`!e. &0 < e ==> rh_radial_integrable (\x. if e <= norm x then &1 else &0)`,
  MATCH_ACCEPT_TAC RH_RADIAL_TAIL_INTEGRABLE);;

let RH_PROBES_RADIAL_DENSITY_MEASURABLE = prove
 (`(\X:real^2. lift(inv(&2 * norm X pow 3))) measurable_on (:real^2)`,
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE_SET) THEN
  EXISTS_TAC `(:real^2) DIFF {vec 0}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN ASM_SMT_TAC[NEGLIGIBLE_SING];
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    SIMP_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_UNIV;
             LEBESGUE_MEASURABLE_CLOSED; CLOSED_SING] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_INV) THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
      ASM_SMT_TAC[REAL_POW_EQ_0; NORM_EQ_0]]]);;

let RH_PROBES_LE_SHELL_OF_LE_PROBE_RADIAL = prove
 (`!q (rho:pl) (v:real^2) (g:real^2->real) s t k.
        1 < q /\ rh_pl_homog rho /\
        (!X. ~(X = vec 0) ==> &0 < rh_pl_fun rho X) /\
        (!X. &0 <= g X) /\ (\X. lift(g X)) measurable_on (:real^2) /\
        (!f:pl. (!X. &0 <= rh_pl_fun f X) /\
                (?e. &0 < e /\ !X. norm X < e ==> rh_pl_fun f X = &0) /\
                (?M. !X. rh_pl_fun f X <= M)
                ==> !d A. &0 < d /\ &0 < A /\
                          rh_frob_cover q (\X. rh_pl_fun f X - d) v A
                          ==> s <= t + k * rh_radial_integral
                                    (\X. max (&0) (rh_pl_fun f X - g X)))
        ==> s <= t + k * rh_radial_integral
                  (\X. if &1 <= rh_pl_fun rho X /\ rh_pl_fun rho X <= &q
                       then max (&0) (v dot X - g X) else &0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f. rh_radial_integral f =
        rh_probes_density_integral (\X. inv(&2 * norm X pow 3)) f`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[rh_radial_integral; rh_radial_integrable;
                rh_probes_density_integral; rh_probes_density_integrable];
    ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_PROBES_LE_SHELL_OF_LE_PROBE THEN
  ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE;
    RH_PROBES_RADIAL_DENSITY_MEASURABLE; RH_PROBES_RADIAL_OUTSIDE;
    rh_radial_integrable; ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
    ABSOLUTELY_INTEGRABLE_EQ; LIFT_NUM]);;
