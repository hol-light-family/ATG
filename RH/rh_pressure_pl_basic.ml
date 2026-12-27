(* ========================================================================= *)
(* Piecewise affine (PL) functions on the momentum plane, generated from     *)
(* affine pairs by max and min, and their pointwise vector lattice API.      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Pairs are those of RH/rh_pressure_pl_pair.ml (real^(2,1)finite_sum,    *)
(*    evaluated by rh_pair_eval).                                            *)
(*  - That a function real^2->real is PL is the inductive predicate          *)
(*    rh_is_pl (rules RH_IS_PL_RULES: pairs, max, min).                      *)
(*  - The PL functions form the new type pl, in bijection with the           *)
(*    functions satisfying rh_is_pl: rh_pl_fun f is the function of f and    *)
(*    rh_pl_mk g is the element of pl with the function g (meaningful when   *)
(*    rh_is_pl g). Validity is in the type, as for momenta.                  *)
(*  - Zero, addition, negation, subtraction, real scalars, max and min, the  *)
(*    pointwise order are the constants rh_pl_zero, rh_pl_add, rh_pl_neg,    *)
(*    rh_pl_sub, rh_pl_smul, rh_pl_sup, rh_pl_inf and rh_pl_le, described by *)
(*    their apply lemmas; the algebraic and order laws (of an ordered real   *)
(*    vector space and a distributive lattice) hold pointwise and follow     *)
(*    from RH_PL_EXT with the apply lemmas. Natural and integer multiples    *)
(*    are rh_pl_smul (&n) and rh_pl_smul (real_of_int n) (both by            *)
(*    RH_PL_SMUL_APPLY).                                                     *)
(*  - Finite sums, suprema and infima of PL functions are rh_pl_sum,         *)
(*    rh_pl_finset_sup and rh_pl_finset_inf over a set (FINITE, and nonempty *)
(*    for the suprema and infima, in the apply lemmas); the real supremum of *)
(*    a family is sup of the image.                                          *)
(*  - A Lipschitz bound is written out with abs and norm                     *)
(*    (RH_PL_EXISTS_LIPSCHITZ); continuity is                                *)
(*    continuous_map (euclidean,euclideanreal) (RH_PL_CONTINUOUS).           *)
(*  - RH_PL_INDUCTION has the motive as a variable.                          *)
(*  - Monotonicity (RH_PL_RESCALE_MONO) is written out with rh_pl_le.        *)
(*  - The infimal convolution rh_pl_conv is defined by the choice operator.  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 73 of the 76 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_pair.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inductive predicate rh_is_pl.                                         *)
(* ------------------------------------------------------------------------- *)

let RH_IS_PL_RULES,RH_IS_PL_INDUCT,RH_IS_PL_CASES = new_inductive_definition
 `(!p:real^(2,1)finite_sum. rh_is_pl (rh_pair_eval p)) /\
  (!f g:real^2->real.
       rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. max (f P) (g P))) /\
  (!f g:real^2->real.
       rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. min (f P) (g P)))`;;

let RH_IS_PL_MUL_MAX = prove
 (`!c x y. &0 <= c
           ==> c * max x y = max (c * x) (c * y) /\
               c * min x y = min (c * x) (c * y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x <= y ==> c * x <= c * y) /\ (y <= x ==> c * y <= c * x)`
  MP_TAC THENL [ASM_SIMP_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
  ASM_SMT_TAC[real_max; real_min]);;

let RH_IS_PL_CONGR = prove
 (`!f g:real^2->real. rh_is_pl f /\ (!P. f P = g P) ==> rh_is_pl g`,
  ASM_SMT_TAC[FUN_EQ_THM]);;

let RH_IS_PL_PAIR = prove
 (`!p:real^(2,1)finite_sum. rh_is_pl (rh_pair_eval p)`,
  REWRITE_TAC[RH_IS_PL_RULES]);;

let RH_IS_PL_MAX = prove
 (`!f g:real^2->real.
        rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. max (f P) (g P))`,
  REWRITE_TAC[RH_IS_PL_RULES]);;

let RH_IS_PL_MIN = prove
 (`!f g:real^2->real.
        rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. min (f P) (g P))`,
  REWRITE_TAC[RH_IS_PL_RULES]);;

let RH_IS_PL_ZERO = prove
 (`rh_is_pl (\P:real^2. &0)`,
  ASM_SMT_TAC[RH_IS_PL_CONGR; RH_IS_PL_PAIR; RH_PAIR_ZERO_APPLY]);;

let RH_IS_PL_ADD_PAIR = prove
 (`!p g:real^2->real.
        rh_is_pl g ==> rh_is_pl (\P. rh_pair_eval p P + g P)`,
  GEN_TAC THEN MATCH_MP_TAC RH_IS_PL_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_CONGR THEN EXISTS_TAC `rh_pair_eval (p + p')` THEN
    REWRITE_TAC[RH_IS_PL_PAIR; RH_PAIR_ADD_APPLY];
    MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P. max ((\P. rh_pair_eval p P + f P) P)
                        ((\P. rh_pair_eval p P + g P) P)` THEN
    ASM_SMT_TAC[RH_IS_PL_MAX];
    MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P. min ((\P. rh_pair_eval p P + f P) P)
                        ((\P. rh_pair_eval p P + g P) P)` THEN
    ASM_SMT_TAC[RH_IS_PL_MIN]]);;

let RH_IS_PL_ADD = prove
 (`!f g:real^2->real.
        rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. f P + g P)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC RH_IS_PL_INDUCT THEN REWRITE_TAC[RH_IS_PL_ADD_PAIR] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P:real^2. max ((\P. (f:real^2->real) P + (g':real^2->real) P) P)
                            ((\P. (g:real^2->real) P + g' P) P)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_IS_PL_MAX THEN ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P:real^2. min ((\P. (f:real^2->real) P + (g':real^2->real) P) P)
                            ((\P. (g:real^2->real) P + g' P) P)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_IS_PL_MIN THEN ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

let RH_IS_PL_NEG = prove
 (`!f:real^2->real. rh_is_pl f ==> rh_is_pl (\P. --(f P))`,
  MATCH_MP_TAC RH_IS_PL_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_CONGR THEN EXISTS_TAC `rh_pair_eval (--p)` THEN
    REWRITE_TAC[RH_IS_PL_PAIR; RH_PAIR_NEG_APPLY];
    MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P:real^2. min ((\P. --((f:real^2->real) P)) P)
                            ((\P. --((g:real^2->real) P)) P)` THEN
    ASM_SMT_TAC[RH_IS_PL_MIN];
    MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `\P:real^2. max ((\P. --((f:real^2->real) P)) P)
                            ((\P. --((g:real^2->real) P)) P)` THEN
    ASM_SMT_TAC[RH_IS_PL_MAX]]);;

let RH_IS_PL_SMUL_NONNEG = prove
 (`!(f:real^2->real) c. rh_is_pl f /\ &0 <= c ==> rh_is_pl (\P. c * f P)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC RH_IS_PL_INDUCT THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_CONGR THEN EXISTS_TAC `rh_pair_eval (c % p)` THEN
    REWRITE_TAC[RH_IS_PL_PAIR; RH_PAIR_SMUL_APPLY];
    ASM_SIMP_TAC[RH_IS_PL_MAX; RH_IS_PL_MUL_MAX];
    ASM_SIMP_TAC[RH_IS_PL_MIN; RH_IS_PL_MUL_MAX]]);;

let RH_IS_PL_SMUL = prove
 (`!(f:real^2->real) c. rh_is_pl f ==> rh_is_pl (\P. c * f P)`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `&0 <= c \/ &0 <= --c`) THEN
  ASM_SMT_TAC[RH_IS_PL_CONGR; RH_IS_PL_NEG; RH_IS_PL_SMUL_NONNEG]);;

let RH_IS_PL_SUB = prove
 (`!f g:real^2->real.
        rh_is_pl f /\ rh_is_pl g ==> rh_is_pl (\P. f P - g P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_IS_PL_CONGR THEN
  EXISTS_TAC `\P:real^2. (f:real^2->real) P + (\P. --((g:real^2->real) P)) P` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_ADD THEN ASM_SIMP_TAC[RH_IS_PL_NEG];
    REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let RH_IS_PL_EXISTS_LIPSCHITZ = prove
 (`!f:real^2->real.
        rh_is_pl f
        ==> ?lip_r. &0 <= lip_r /\ !x y. abs(f x - f y) <= lip_r * norm(x - y)`,
  MATCH_MP_TAC RH_IS_PL_INDUCT THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `norm(rh_pair_site p)` THEN
    REWRITE_TAC[NORM_POS_LE; RH_PAIR_LIPSCHITZ];
    EXISTS_TAC `lip_r + lip_r':real` THEN ASM_SMT_TAC[];
    EXISTS_TAC `lip_r + lip_r':real` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type of PL functions.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_PL_EXISTS = prove
 (`?f:real^2->real. rh_is_pl f`,
  MESON_TAC[RH_IS_PL_RULES]);;

let RH_PL_TYBIJ = new_type_definition "pl" ("rh_pl_mk","rh_pl_fun")
  RH_PL_EXISTS;;

let RH_PL_FUN = prove
 (`!f:pl. rh_is_pl (rh_pl_fun f)`,
  MESON_TAC[RH_PL_TYBIJ]);;

let RH_PL_EXT = prove
 (`!f g:pl. (!P. rh_pl_fun f P = rh_pl_fun g P) ==> f = g`,
  ASM_SMT_TAC[FUN_EQ_THM; RH_PL_TYBIJ]);;

let RH_PL_MK_APPLY = prove
 (`!(g:real^2->real) P. rh_is_pl g ==> rh_pl_fun (rh_pl_mk g) P = g P`,
  MESON_TAC[RH_PL_TYBIJ]);;

let rh_pair_pl = new_definition
 `rh_pair_pl (p:real^(2,1)finite_sum) = rh_pl_mk (rh_pair_eval p)`;;

let RH_PAIR_PL_APPLY = prove
 (`!(p:real^(2,1)finite_sum) P. rh_pl_fun (rh_pair_pl p) P = rh_pair_eval p P`,
  SIMP_TAC[rh_pair_pl; RH_PL_MK_APPLY; RH_IS_PL_PAIR]);;

(* ------------------------------------------------------------------------- *)
(* The vector lattice operations and the order.                              *)
(* ------------------------------------------------------------------------- *)

let rh_pl_zero = new_definition
 `rh_pl_zero = rh_pl_mk (\P. &0)`;;

let rh_pl_add = new_definition
 `rh_pl_add (f:pl) (g:pl) = rh_pl_mk (\P. rh_pl_fun f P + rh_pl_fun g P)`;;

let rh_pl_neg = new_definition
 `rh_pl_neg (f:pl) = rh_pl_mk (\P. --(rh_pl_fun f P))`;;

let rh_pl_sub = new_definition
 `rh_pl_sub (f:pl) (g:pl) = rh_pl_mk (\P. rh_pl_fun f P - rh_pl_fun g P)`;;

let rh_pl_smul = new_definition
 `rh_pl_smul (c:real) (f:pl) = rh_pl_mk (\P. c * rh_pl_fun f P)`;;

let rh_pl_sup = new_definition
 `rh_pl_sup (f:pl) (g:pl) =
    rh_pl_mk (\P. max (rh_pl_fun f P) (rh_pl_fun g P))`;;

let rh_pl_inf = new_definition
 `rh_pl_inf (f:pl) (g:pl) =
    rh_pl_mk (\P. min (rh_pl_fun f P) (rh_pl_fun g P))`;;

let rh_pl_le = new_definition
 `rh_pl_le (f:pl) (g:pl) <=> !P. rh_pl_fun f P <= rh_pl_fun g P`;;

let RH_PL_ZERO_APPLY = prove
 (`!P. rh_pl_fun rh_pl_zero P = &0`,
  SIMP_TAC[rh_pl_zero; RH_PL_MK_APPLY; RH_IS_PL_ZERO]);;

let RH_PL_ADD_APPLY = prove
 (`!(f:pl) g P. rh_pl_fun (rh_pl_add f g) P = rh_pl_fun f P + rh_pl_fun g P`,
  SIMP_TAC[rh_pl_add; RH_PL_MK_APPLY; RH_IS_PL_ADD; RH_PL_FUN; ETA_AX]);;

let RH_PL_NEG_APPLY = prove
 (`!(f:pl) P. rh_pl_fun (rh_pl_neg f) P = --(rh_pl_fun f P)`,
  SIMP_TAC[rh_pl_neg; RH_PL_MK_APPLY; RH_IS_PL_NEG; RH_PL_FUN; ETA_AX]);;

let RH_PL_SUB_APPLY = prove
 (`!(f:pl) g P. rh_pl_fun (rh_pl_sub f g) P = rh_pl_fun f P - rh_pl_fun g P`,
  SIMP_TAC[rh_pl_sub; RH_PL_MK_APPLY; RH_IS_PL_SUB; RH_PL_FUN; ETA_AX]);;

let RH_PL_SMUL_APPLY = prove
 (`!c (f:pl) P. rh_pl_fun (rh_pl_smul c f) P = c * rh_pl_fun f P`,
  SIMP_TAC[rh_pl_smul; RH_PL_MK_APPLY; RH_IS_PL_SMUL; RH_PL_FUN; ETA_AX]);;

let RH_PL_SUP_APPLY = prove
 (`!(f:pl) g P.
        rh_pl_fun (rh_pl_sup f g) P = max (rh_pl_fun f P) (rh_pl_fun g P)`,
  SIMP_TAC[rh_pl_sup; RH_PL_MK_APPLY; RH_IS_PL_MAX; RH_PL_FUN; ETA_AX]);;

let RH_PL_INF_APPLY = prove
 (`!(f:pl) g P.
        rh_pl_fun (rh_pl_inf f g) P = min (rh_pl_fun f P) (rh_pl_fun g P)`,
  SIMP_TAC[rh_pl_inf; RH_PL_MK_APPLY; RH_IS_PL_MIN; RH_PL_FUN; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums and finite extrema.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_pl_sum = new_definition
 `rh_pl_sum (s:I->bool) (f:I->pl) =
    rh_pl_mk (\P. sum s (\i. rh_pl_fun (f i) P))`;;

let rh_pl_finset_sup = new_definition
 `rh_pl_finset_sup (s:I->bool) (f:I->pl) =
    rh_pl_mk (\P. sup (IMAGE (\i. rh_pl_fun (f i) P) s))`;;

let rh_pl_finset_inf = new_definition
 `rh_pl_finset_inf (s:I->bool) (f:I->pl) =
    rh_pl_mk (\P. inf (IMAGE (\i. rh_pl_fun (f i) P) s))`;;

let RH_IS_PL_SUM = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s ==> rh_is_pl (\P. sum s (\i. rh_pl_fun (f i) P))`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; RH_IS_PL_ZERO] THEN ASM_SMT_TAC[RH_IS_PL_ADD; RH_PL_FUN]);;

let RH_IS_PL_FINSET_SUP = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {})
        ==> rh_is_pl (\P. sup (IMAGE (\i. rh_pl_fun (f i) P) s))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; NOT_INSERT_EMPTY] THEN
  ASM_SMT_TAC[RH_PL_FUN; ETA_AX; RH_IS_PL_MAX]);;

let RH_IS_PL_FINSET_INF = prove
 (`!(s:I->bool) (f:I->pl).
        FINITE s /\ ~(s = {})
        ==> rh_is_pl (\P. inf (IMAGE (\i. rh_pl_fun (f i) P) s))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IMAGE_CLAUSES; INF_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; NOT_INSERT_EMPTY] THEN
  ASM_SMT_TAC[RH_PL_FUN; ETA_AX; RH_IS_PL_MIN]);;

let RH_PL_SUM_APPLY = prove
 (`!(s:I->bool) (f:I->pl) P.
        FINITE s
        ==> rh_pl_fun (rh_pl_sum s f) P = sum s (\i. rh_pl_fun (f i) P)`,
  SIMP_TAC[rh_pl_sum; RH_PL_MK_APPLY; RH_IS_PL_SUM]);;

let RH_PL_SUP_PRIME_APPLY = prove
 (`!(s:I->bool) (f:I->pl) P.
        FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_pl_finset_sup s f) P =
            sup (IMAGE (\i. rh_pl_fun (f i) P) s)`,
  SIMP_TAC[rh_pl_finset_sup; RH_PL_MK_APPLY; RH_IS_PL_FINSET_SUP]);;

let RH_PL_INF_PRIME_APPLY = prove
 (`!(s:I->bool) (f:I->pl) P.
        FINITE s /\ ~(s = {})
        ==> rh_pl_fun (rh_pl_finset_inf s f) P =
            inf (IMAGE (\i. rh_pl_fun (f i) P) s)`,
  SIMP_TAC[rh_pl_finset_inf; RH_PL_MK_APPLY; RH_IS_PL_FINSET_INF]);;

(* ------------------------------------------------------------------------- *)
(* Constants, Lipschitz continuity, continuity, induction.                   *)
(* ------------------------------------------------------------------------- *)

let rh_pl_const = new_definition
 `rh_pl_const (c:real) = rh_pl_mk (\P. c)`;;

let RH_IS_PL_CONST = prove
 (`!c. rh_is_pl (\P:real^2. c)`,
  GEN_TAC THEN MATCH_MP_TAC RH_IS_PL_CONGR THEN
  EXISTS_TAC `rh_pair_eval (rh_pair_mk (vec 0) c)` THEN
  REWRITE_TAC[RH_IS_PL_PAIR; RH_PAIR_MK_APPLY; DOT_LZERO; REAL_ADD_LID]);;

let RH_PL_CONST_APPLY = prove
 (`!c P. rh_pl_fun (rh_pl_const c) P = c`,
  SIMP_TAC[rh_pl_const; RH_PL_MK_APPLY; RH_IS_PL_CONST]);;

let RH_PL_CONST_ZERO = prove
 (`rh_pl_const (&0) = rh_pl_zero`,
  REWRITE_TAC[rh_pl_const; rh_pl_zero]);;

let RH_PL_EXISTS_LIPSCHITZ = prove
 (`!f:pl. ?lip_r. &0 <= lip_r /\
                !x y. abs(rh_pl_fun f x - rh_pl_fun f y) <= lip_r * norm(x - y)`,
  ASM_SMT_TAC[RH_IS_PL_EXISTS_LIPSCHITZ; RH_PL_FUN]);;

let RH_PL_CONTINUOUS = prove
 (`!f:pl. continuous_map (euclidean,euclideanreal) (rh_pl_fun f)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
    LIPSCHITZ_IMP_CONTINUOUS_ON; RH_PL_EXISTS_LIPSCHITZ; o_THM; LIFT_SUB; NORM_LIFT]);;

let RH_PL_INDUCTION = prove
 (`!motive:pl->bool.
        (!p. motive (rh_pair_pl p)) /\
        (!f g. motive f /\ motive g ==> motive (rh_pl_sup f g)) /\
        (!f g. motive f /\ motive g ==> motive (rh_pl_inf f g))
        ==> !f. motive f`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!h:real^2->real. rh_is_pl h ==> rh_is_pl h /\ motive (rh_pl_mk h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_INDUCT THEN REWRITE_TAC[RH_IS_PL_PAIR] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM rh_pair_pl]; ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RH_IS_PL_MAX; RH_IS_PL_MIN] THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`rh_pl_mk f`; `rh_pl_mk g`] o
        check (free_in `rh_pl_sup` o concl));
      FIRST_X_ASSUM(MP_TAC o SPECL [`rh_pl_mk f`; `rh_pl_mk g`] o
        check (free_in `rh_pl_inf` o concl))] THEN
    ASM_SIMP_TAC[rh_pl_sup; rh_pl_inf; RH_PL_MK_APPLY];
    ASM_SMT_TAC[RH_PL_TYBIJ]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_pl_pre_scale = new_definition
 `rh_pl_pre_scale (f:pl) (t:real) = rh_pl_mk (\P. rh_pl_fun f (t % P))`;;

let RH_IS_PL_PRE_SCALE = prove
 (`!c (h:real^2->real). rh_is_pl h ==> rh_is_pl (\P. h (c % P))`,
  GEN_TAC THEN MATCH_MP_TAC RH_IS_PL_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RH_IS_PL_CONGR THEN
    EXISTS_TAC `rh_pair_eval (rh_pair_mk (c % rh_pair_site p) (rh_pair_b p))` THEN
    ASM_SIMP_TAC[RH_IS_PL_PAIR; RH_PAIR_MK_APPLY; RH_PAIR_APPLY_DEF; DOT_LMUL; DOT_RMUL];
    ASM_SIMP_TAC[RH_IS_PL_MAX];
    ASM_SIMP_TAC[RH_IS_PL_MIN]]);;

let RH_PL_PRE_SCALE_APPLY = prove
 (`!(f:pl) c P. rh_pl_fun (rh_pl_pre_scale f c) P = rh_pl_fun f (c % P)`,
  SIMP_TAC[rh_pl_pre_scale; RH_PL_MK_APPLY; RH_IS_PL_PRE_SCALE; RH_PL_FUN]);;

let rh_pl_rescale = new_definition
 `rh_pl_rescale (f:pl) (t:real) = rh_pl_smul (inv t) (rh_pl_pre_scale f t)`;;

let RH_PL_RESCALE_APPLY = prove
 (`!(f:pl) c P. rh_pl_fun (rh_pl_rescale f c) P = rh_pl_fun f (c % P) / c`,
  REWRITE_TAC[rh_pl_rescale; RH_PL_SMUL_APPLY; RH_PL_PRE_SCALE_APPLY; real_div; REAL_MUL_SYM]);;

let RH_PL_RESCALE_ONE = prove
 (`!f:pl. rh_pl_rescale f (&1) = f`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_RESCALE_APPLY; VECTOR_MUL_LID]);;

let RH_PL_RESCALE_RESCALE = prove
 (`!(f:pl) s t. rh_pl_rescale (rh_pl_rescale f s) t = rh_pl_rescale f (s * t)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PL_RESCALE_APPLY; VECTOR_MUL_ASSOC; real_div; REAL_INV_MUL]);;

let RH_PL_RESCALE_MONO = prove
 (`!c (f:pl) g.
        &0 <= c /\ rh_pl_le f g
        ==> rh_pl_le (rh_pl_rescale f c) (rh_pl_rescale g c)`,
  ASM_SMT_TAC[rh_pl_le; RH_PL_RESCALE_APPLY; REAL_LE_DIV2_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Convexity, homogeneity, infimal convolution.                              *)
(* ------------------------------------------------------------------------- *)

let rh_pl_cvx = new_definition
 `rh_pl_cvx (f:pl) <=>
    ?s:real^(2,1)finite_sum->bool.
        FINITE s /\ ~(s = {}) /\ f = rh_pl_finset_sup s rh_pair_pl`;;

let rh_pl_homog = new_definition
 `rh_pl_homog (f:pl) <=>
    !a. &0 <= a ==> !P. rh_pl_fun f (a % P) = a * rh_pl_fun f P`;;

let rh_pl_finite_conv = new_definition
 `rh_pl_finite_conv (f:pl) (g:pl) <=>
    ?M. !P. M <= rh_pl_fun f P + rh_pl_fun g (--P)`;;

let rh_pl_conv = new_definition
 `rh_pl_conv (f:pl) (g:pl) =
    @h:pl. (!P Q. rh_pl_fun h (P + Q) <= rh_pl_fun f P + rh_pl_fun g Q) /\
           (!X. ?P Q. P + Q = X /\
                      rh_pl_fun h X = rh_pl_fun f P + rh_pl_fun g Q)`;;

(* ------------------------------------------------------------------------- *)
(* Pairs as PL functions.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PAIR_CVX = prove
 (`!p:real^(2,1)finite_sum. rh_pl_cvx (rh_pair_pl p)`,
  GEN_TAC THEN REWRITE_TAC[rh_pl_cvx] THEN
  EXISTS_TAC `{p:real^(2,1)finite_sum}` THEN
  ASM_SMT_TAC[FINITE_SING; RH_PL_EXT; RH_PL_SUP_PRIME_APPLY; IMAGE_CLAUSES;
    SUP_SING]);;

let RH_PAIR_HOMOG = prove
 (`!p:real^(2,1)finite_sum. rh_pair_b p = &0 ==> rh_pl_homog (rh_pair_pl p)`,
  ASM_SMT_TAC[rh_pl_homog; RH_PAIR_PL_APPLY; RH_PAIR_APPLY_DEF; DOT_RMUL]);;

let RH_PAIR_PL_ZERO = prove
 (`rh_pair_pl (vec 0) = rh_pl_zero`,
  MATCH_MP_TAC RH_PL_EXT THEN
  REWRITE_TAC[RH_PAIR_PL_APPLY; RH_PL_ZERO_APPLY; RH_PAIR_ZERO_APPLY]);;

let RH_PAIR_PL_ADD = prove
 (`!p q:real^(2,1)finite_sum.
        rh_pair_pl (p + q) = rh_pl_add (rh_pair_pl p) (rh_pair_pl q)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PAIR_PL_APPLY; RH_PL_ADD_APPLY; RH_PAIR_ADD_APPLY]);;

let RH_PAIR_PL_NEG = prove
 (`!p:real^(2,1)finite_sum. rh_pair_pl (--p) = rh_pl_neg (rh_pair_pl p)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PAIR_PL_APPLY; RH_PL_NEG_APPLY; RH_PAIR_NEG_APPLY]);;

let RH_PAIR_PL_SMUL = prove
 (`!r (p:real^(2,1)finite_sum).
        rh_pair_pl (r % p) = rh_pl_smul r (rh_pair_pl p)`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PAIR_PL_APPLY; RH_PL_SMUL_APPLY; RH_PAIR_SMUL_APPLY]);;

let RH_PAIR_PL_RESCALE = prove
 (`!(p:real^(2,1)finite_sum) r.
        ~(r = &0)
        ==> rh_pair_pl (rh_pair_rescale p r) = rh_pl_rescale (rh_pair_pl p) r`,
  ASM_SMT_TAC[RH_PL_EXT; RH_PAIR_PL_APPLY; RH_PL_RESCALE_APPLY; RH_PAIR_RESCALE_APPLY]);;
