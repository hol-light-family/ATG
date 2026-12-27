(* ========================================================================= *)
(* One theorem, BEAL_MEAN_SOLVE: a mean can satisfy any additive family of   *)
(* bounded-cost inequalities that is weakly feasible one inequality at a     *)
(* time.                                                                     *)
(*                                                                           *)
(* Two definitions, for the proof:                                           *)
(*   beal_mean_solve_space s       the functions bounded on s that vanish    *)
(*                                 outside s                                 *)
(*   beal_mean_solve_cone s S      the pairs (g,c), g in that space, such    *)
(*                                 that for some d and every t with &0 <= t  *)
(*                                 a member f of S has                       *)
(*                                 f y <= t * (c - g y) + d on s             *)
(*                                                                           *)
(* Encoding. The space is a set s:X->bool (Beal/beal_mean_basic.ml). The     *)
(* family of the inequalities &0 <= m f is a set S of functions X->real, of  *)
(* which only the values on s matter; it need not be closed under changes    *)
(* outside s.                                                                *)
(* - The hypothesis on zero is: some member of S vanishes on s. (The form    *)
(*   with the zero function itself, (\x. &0) IN S, is the special case       *)
(*   z = \x. &0.)                                                            *)
(* - The point of the feasibility hypothesis is in s.                        *)
(* - The conclusion names the carrier: beal_mean s m.                        *)
(* Proof: the M. Riesz extension in the form LIB_RIESZ_CONE_MINORANT         *)
(* (Tensor/lib_riesz_extension.ml, in the prelude) on beal_mean_solve_space  *)
(* s with the cone beal_mean_solve_cone s S gives a functional L that is     *)
(* linear, positive, 1 on the indicator of s and nonnegative on the          *)
(* restrictions of the members of S (BEAL_MEAN_SOLVE_FUNCTIONAL); it is      *)
(* extended to all functions by BEAL_ASYM_SUPPORT_LINEAR_EXTENSION and the   *)
(* mean is m f = L (\a. if a IN s then f a else &0). Lemmas:                 *)
(* BEAL_MEAN_SOLVE_POW, _SCALE, _SPACE, _CONE, _SPACE_ADD, _SPACE_MUL,       *)
(* _SPACE_RESTRICT, _CONE_LE, _CONE_ADD, _CONE_MUL, _CONE_POS, _CONE_MEM,    *)
(* _FUNCTIONAL.                                                              *)
(* Inputs: Beal/beal_mean_basic.ml (beal_mean, beal_mean_bdd);               *)
(* Beal/beal_mean_support_extend.ml (through it                              *)
(* Beal/beal_asymptotic_support_extend.ml:                                   *)
(* BEAL_ASYM_SUPPORT_LINEAR_EXTENSION, for the proof);                       *)
(* Tensor/lib_riesz_extension.ml through the prelude.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_mean_basic.ml";;
needs "Beal/beal_mean_support_extend.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The proof of BEAL_MEAN_SOLVE: lemmas and two definitions.                 *)
(* BEAL_MEAN_SOLVE_POW gives the members of S below the multiples &n * f,    *)
(* BEAL_MEAN_SOLVE_SCALE those below t * f + d for all t with &0 <= t,       *)
(* BEAL_MEAN_SOLVE_CONE_POS the hypothesis of LIB_RIESZ_CONE_MINORANT        *)
(* (Tensor/lib_riesz_extension.ml) on the pairs ((\a. &0),y) of the cone,    *)
(* and BEAL_MEAN_SOLVE_FUNCTIONAL the functional given by that theorem (the  *)
(* M. Riesz extension).                                                      *)
let BEAL_MEAN_SOLVE_POW = prove
 (`!(s:X->bool) S f.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        f IN S
        ==> !n. ?g. g IN S /\ !x. x IN s ==> g x <= &n * f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `z:X->real` THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_LE_REFL];
    FIRST_X_ASSUM(X_CHOOSE_THEN `g:X->real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:X->real`; `f:X->real`]) THEN
    ASM_SMT_TAC[]]);;

let BEAL_MEAN_SOLVE_SCALE = prove
 (`!(s:X->bool) S f.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        f IN S /\ beal_mean_bdd s f
        ==> ?d. !t. &0 <= t
                    ==> ?g. g IN S /\ !x. x IN s ==> g x <= t * f x + d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o GEN_REWRITE_RULE I [beal_mean_bdd]) THEN
  EXISTS_TAC `abs b` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:real` FLOOR_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `t:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MEAN_SOLVE_POW) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:X->real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `x:X`)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&n * (f:X->real) x` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(t - n) * --f <= b ==> n * f <= t * f + b`) THEN
  TRANS_TAC REAL_LE_TRANS `(t - &n) * abs b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

(* The space: the functions bounded on s, normalized to vanish outside s *)
let beal_mean_solve_space = new_definition
 `beal_mean_solve_space (s:X->bool) =
    {g:X->real | (?b. !x. x IN s ==> abs(g x) <= b) /\
                 (!x. ~(x IN s) ==> g x = &0)}`;;

(* The cone, as pairs: (g,c) is in it iff for some d and every t with        *)
(* &0 <= t a member f of S has f y <= t * (c - g y) + d on s (so that        *)
(* LIB_RIESZ_CONE_MINORANT gives L g <= c)                                   *)
let beal_mean_solve_cone = new_definition
 `beal_mean_solve_cone (s:X->bool) (S:(X->real)->bool) =
    {(g,c) | g IN beal_mean_solve_space s /\
             ?d. !t. &0 <= t
                     ==> ?f. f IN S /\
                             !y. y IN s ==> f y <= t * (c - g y) + d}`;;

let BEAL_MEAN_SOLVE_SPACE = prove
 (`!(s:X->bool) g.
        g IN beal_mean_solve_space s <=>
        (?b. !x. x IN s ==> abs(g x) <= b) /\ (!x. ~(x IN s) ==> g x = &0)`,
  REWRITE_TAC[beal_mean_solve_space; IN_ELIM_THM]);;

let BEAL_MEAN_SOLVE_CONE = prove
 (`!(s:X->bool) S g c.
        (g,c) IN beal_mean_solve_cone s S <=>
        g IN beal_mean_solve_space s /\
        ?d. !t. &0 <= t
                ==> ?f. f IN S /\ !y. y IN s ==> f y <= t * (c - g y) + d`,
  REWRITE_TAC[beal_mean_solve_cone; IN_ELIM_PAIR_THM]);;

let BEAL_MEAN_SOLVE_SPACE_ADD = prove
 (`!(s:X->bool) x y.
        x IN beal_mean_solve_space s /\ y IN beal_mean_solve_space s
        ==> (\a. x a + y a) IN beal_mean_solve_space s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_SPACE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`) ASSUME_TAC)) THEN
  ASM_SIMP_TAC[REAL_ADD_LID] THEN EXISTS_TAC `b + c:real` THEN
  ASM_SMT_TAC[]);;

let BEAL_MEAN_SOLVE_SPACE_MUL = prove
 (`!(s:X->bool) c x.
        x IN beal_mean_solve_space s
        ==> (\a. c * x a) IN beal_mean_solve_space s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_SPACE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) ASSUME_TAC) THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO] THEN EXISTS_TAC `abs c * b` THEN
  ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]);;

(* the restriction to s of a function bounded on s is in the space *)
let BEAL_MEAN_SOLVE_SPACE_RESTRICT = prove
 (`!(s:X->bool) f.
        beal_mean_bdd s f
        ==> (\a. if a IN s then f a else &0) IN beal_mean_solve_space s`,
  ASM_SMT_TAC[BEAL_MEAN_SOLVE_SPACE; beal_mean_bdd]);;

(* a pair (g,c) with g <= c on s is in the cone *)
let BEAL_MEAN_SOLVE_CONE_LE = prove
 (`!(s:X->bool) S g c.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        g IN beal_mean_solve_space s /\ (!y. y IN s ==> g y <= c)
        ==> (g,c) IN beal_mean_solve_cone s S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_CONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:X->real` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `&0` THEN ASM_SMT_TAC[REAL_LE_MUL]);;

let BEAL_MEAN_SOLVE_CONE_ADD = prove
 (`!(s:X->bool) S x y x' y'.
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        (x,y) IN beal_mean_solve_cone s S /\
        (x',y') IN beal_mean_solve_cone s S
        ==> ((\a. x a + x' a),y + y') IN beal_mean_solve_cone s S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_CONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d:real`))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d':real`)))) THEN
  ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_ADD] THEN
  EXISTS_TAC `d + d':real` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:real`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:X->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:X->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:X->real`; `g:X->real`]) THEN
  ASM_SMT_TAC[]);;

let BEAL_MEAN_SOLVE_CONE_MUL = prove
 (`!(s:X->bool) S c x y.
        &0 <= c /\ (x,y) IN beal_mean_solve_cone s S
        ==> ((\a. c * x a),c * y) IN beal_mean_solve_cone s S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_CONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d:real`))) THEN
  ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_MUL] THEN
  EXISTS_TAC `d:real` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t * c:real`) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let BEAL_MEAN_SOLVE_CONE_POS = prove
 (`!(s:X->bool) S y.
        (!f e. f IN S /\ &0 < e ==> ?x. x IN s /\ &0 <= f x + e) /\
        ((\a. &0),y) IN beal_mean_solve_cone s S
        ==> &0 <= y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_SOLVE_CONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d:real`))) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(abs d + &2) / --y`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:X->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:X->real`; `&1`]) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:X` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:X`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(abs d + &2) / --y * (y - &0) = --(abs d + &2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `y < &0` THEN CONV_TAC REAL_FIELD; ASM_REAL_ARITH_TAC]);;

let BEAL_MEAN_SOLVE_CONE_MEM = prove
 (`!(s:X->bool) S f.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        f IN S /\ beal_mean_bdd s f
        ==> ((\a. -- &1 * (if a IN s then f a else &0)),&0) IN
            beal_mean_solve_cone s S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[BEAL_MEAN_SOLVE_CONE;
    BEAL_MEAN_SOLVE_SPACE_MUL; BEAL_MEAN_SOLVE_SPACE_RESTRICT] THEN
  MP_TAC(SPEC_ALL BEAL_MEAN_SOLVE_SCALE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN ASM_SMT_TAC[]);;

let BEAL_MEAN_SOLVE_FUNCTIONAL = prove
 (`!(s:X->bool) S.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        (!f e. f IN S /\ &0 < e ==> ?x. x IN s /\ &0 <= f x + e) /\
        (!f. f IN S ==> beal_mean_bdd s f)
        ==> ?L. (!x y. x IN beal_mean_solve_space s /\
                       y IN beal_mean_solve_space s
                       ==> L (\a. x a + y a) = L x + L y) /\
                (!c x. x IN beal_mean_solve_space s
                       ==> L (\a. c * x a) = c * L x) /\
                (!x. x IN beal_mean_solve_space s /\ (!a. &0 <= x a)
                     ==> &0 <= L x) /\
                L (\a. if a IN s then &1 else &0) = &1 /\
                (!f. f IN S ==> &0 <= L (\a. if a IN s then f a else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?z. z IN S /\ !x:X. x IN s ==> z x = &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a:X. &0) IN beal_mean_solve_space s` ASSUME_TAC THENL
   [REWRITE_TAC[BEAL_MEAN_SOLVE_SPACE; REAL_ABS_NUM] THEN
    EXISTS_TAC `&0` THEN REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_mean_solve_space (s:X->bool)`;
                 `beal_mean_solve_cone (s:X->bool) S`]
    LIB_RIESZ_CONE_MINORANT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BEAL_MEAN_SOLVE_SPACE_ADD; BEAL_MEAN_SOLVE_SPACE_MUL] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[BEAL_MEAN_SOLVE_CONE];
      ASM_SIMP_TAC[BEAL_MEAN_SOLVE_CONE_LE; REAL_LE_REFL];
      ASM_SIMP_TAC[BEAL_MEAN_SOLVE_CONE_ADD];
      ASM_SIMP_TAC[BEAL_MEAN_SOLVE_CONE_MUL];
      X_GEN_TAC `g:X->real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_MEAN_SOLVE_SPACE]) THEN
      DISCH_THEN(X_CHOOSE_TAC `b:real` o CONJUNCT1) THEN
      EXISTS_TAC `b:real` THEN ASM_SMT_TAC[BEAL_MEAN_SOLVE_CONE_LE];
      ASM_SMT_TAC[BEAL_MEAN_SOLVE_CONE_POS];
      ASM_SMT_TAC[BEAL_MEAN_SOLVE_CONE_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:(X->real)->real` THEN
  INTRO_TAC "Ladd Lmul Lpos Lle" THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `x <= &1 /\ -- &1 * x <= -- &1 ==> x = &1`) THEN
    REMOVE_THEN "Lmul" (fun th -> ASM_SIMP_TAC[GSYM th;
      BEAL_MEAN_SOLVE_SPACE_RESTRICT; BEAL_MEAN_BDD_CONST]) THEN CONJ_TAC THEN
    REMOVE_THEN "Lle" MATCH_MP_TAC THEN
    MATCH_MP_TAC BEAL_MEAN_SOLVE_CONE_LE THEN
    ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_MUL; BEAL_MEAN_SOLVE_SPACE_RESTRICT;
      BEAL_MEAN_BDD_CONST] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `f:X->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `-- &1 * x <= &0 ==> &0 <= x`) THEN
    REMOVE_THEN "Lmul" (fun th ->
      ASM_SIMP_TAC[GSYM th; BEAL_MEAN_SOLVE_SPACE_RESTRICT]) THEN
    ASM_SIMP_TAC[BEAL_MEAN_SOLVE_CONE_MEM]]);;

let BEAL_MEAN_SOLVE = prove
 (`!(s:X->bool) S.
        (?z. z IN S /\ !x. x IN s ==> z x = &0) /\
        (!f g. f IN S /\ g IN S
               ==> ?h. h IN S /\ !x. x IN s ==> h x <= f x + g x) /\
        (!f e. f IN S /\ &0 < e ==> ?x. x IN s /\ &0 <= f x + e) /\
        (!f. f IN S ==> beal_mean_bdd s f)
        ==> ?m. beal_mean s m /\ !f. f IN S ==> &0 <= m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_MEAN_SOLVE_FUNCTIONAL) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  INTRO_TAC "@L. Ladd Lmul Lpos Lone LS" THEN
  MP_TAC(ISPECL [`beal_mean_solve_space (s:X->bool)`; `L:(X->real)->real`]
    BEAL_ASYM_SUPPORT_LINEAR_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_ADD; BEAL_MEAN_SOLVE_SPACE_MUL];
    INTRO_TAC "@M. Madd Mmul Mext"] THEN
  SUBGOAL_THEN
   `!f:X->real. beal_mean_bdd s f
                ==> (M:(X->real)->real) (\a. if a IN s then f a else &0) =
                    (L:(X->real)->real) (\a. if a IN s then f a else &0)`
  (LABEL_TAC "ML") THENL
   [ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_RESTRICT]; ALL_TAC] THEN
  EXISTS_TAC
   `\f:X->real. (M:(X->real)->real) (\a. if a IN s then f a else &0)` THEN
  REWRITE_TAC[beal_mean] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "Madd" (fun th -> REWRITE_TAC[GSYM th]) THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    USE_THEN "Mmul" (fun th -> REWRITE_TAC[GSYM th]) THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `c:real` THEN
    REMOVE_THEN "Mmul" (MP_TAC o ISPECL
     [`c:real`; `\a:X. if a IN s then &1 else &0`]) THEN
    USE_THEN "ML" (MP_TAC o SPEC `(\a. &1):X->real`) THEN
    REWRITE_TAC[BEAL_MEAN_BDD_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `beal_mean_bdd (s:X->bool) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[BEAL_MEAN_BDD_OF_INTERVAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "Lpos" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_MEAN_SOLVE_SPACE_RESTRICT] THEN ASM_SMT_TAC[];
    X_GEN_TAC `f:X->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

type_invention_error := false;;
