(* ========================================================================= *)
(* Means: finitely additive averages on the real functions on a set, linear  *)
(* on ALL functions, normalized, and nonnegative on the functions that are   *)
(* nonnegative and bounded above; bounded functions; pushforward and         *)
(* evaluation means.                                                         *)
(*                                                                           *)
(*   beal_mean s m                 m:(X->real)->real is a mean on the        *)
(*                                 functions on the set s                    *)
(*   beal_mean_bdd s f             f is bounded on s                         *)
(*   beal_mean_map m g             the pushforward of m along g              *)
(*   beal_mean_pure x              the evaluation at x                       *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - The conditions of a mean: BEAL_MEAN_LOCAL (locality), BEAL_MEAN_CONST,  *)
(*   and linearity: BEAL_MEAN_ADD, _SUB, _NEG, _MUL, _SUM.                   *)
(* - Bounded functions: BEAL_MEAN_BDD_CONST, _OF_INTERVAL, _COMP, _ADD,      *)
(*   _SUB, _SMUL, _SUM.                                                      *)
(* - Means: BEAL_MEAN_NONNEG, _MONO, _LE_CONST, _CONST_LE, _NONEMPTY.        *)
(* - BEAL_MEAN_MAP and BEAL_MEAN_PURE (the pushforward and the evaluation    *)
(*   are means), BEAL_MEAN_MAP_APPLY.                                        *)
(* - BEAL_MEAN_BDD_CONGR (beal_mean_bdd s f depends on the values of f on s  *)
(*   only).                                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The domain of a mean is a SET s:X->bool of a HOL type (the sample       *)
(*   spaces of the calculus are not whole types: the positive reals, spaces  *)
(*   of sequences). A function on s is a HOL function X->real of which only  *)
(*   the values on s matter, and a mean is a functional m:(X->real)->real    *)
(*   on ALL HOL functions that is LOCAL (it depends on the values on s       *)
(*   only: first conjunct of beal_mean, BEAL_MEAN_LOCAL). So the mean of f   *)
(*   is m f, and equality of means is HOL equality.                          *)
(* - Linearity is on all functions, bounded or not, so that BEAL_MEAN_ADD,   *)
(*   _SUB, _SUM rewrite without hypotheses of boundedness.                   *)
(* - beal_mean_bdd s f says that f is bounded ON s. Every hypothesis on the  *)
(*   values of a function is for all x in s.                                 *)
(* - Finite sums are sums over a set k with FINITE k (BEAL_MEAN_SUM and      *)
(*   BEAL_MEAN_BDD_SUM are false for infinite k).                            *)
(* - The mean is the function itself. The laws of a linear map that are      *)
(*   used later are BEAL_MEAN_ADD, _MUL, _SUB, _NEG, _SUM; the value &0 on   *)
(*   the zero function is BEAL_MEAN_CONST with c = &0.                       *)
(* - Compositions and scalar multiples are written out: \x. f (g x),         *)
(*   \x. c * f x. beal_mean_map and beal_mean_pure are defined applied to    *)
(*   the function, so that BEAL_MEAN_MAP_APPLY is the definition of          *)
(*   beal_mean_map.                                                          *)
(* Inputs: real analysis of the library only (through Beal/beal_prelude.ml). *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Means on the functions on a set s of the type X.                          *)
(* The conjuncts: locality; additivity and homogeneity; the value on         *)
(* constants; nonnegativity.                                                 *)
(* ------------------------------------------------------------------------- *)

let beal_mean = new_definition
 `beal_mean (s:X->bool) (m:(X->real)->real) <=>
    (!f g. (!x. x IN s ==> f x = g x) ==> m f = m g) /\
    (!f g. m (\x. f x + g x) = m f + m g) /\
    (!c f. m (\x. c * f x) = c * m f) /\
    (!c. m (\x. c) = c) /\
    (!f c. (!x. x IN s ==> &0 <= f x) /\ (!x. x IN s ==> f x <= c)
           ==> &0 <= m f)`;;

let beal_mean_bdd = new_definition
 `beal_mean_bdd (s:X->bool) (f:X->real) <=>
    ?c. !x. x IN s ==> abs(f x) <= c`;;

(* The pushforward along g:X->Y, applied to a function on Y *)
let beal_mean_map = new_definition
 `beal_mean_map (m:(X->real)->real) (g:X->Y) (f:Y->real) = m (\x. f (g x))`;;

(* The evaluation at x, applied to a function *)
let beal_mean_pure = new_definition
 `beal_mean_pure (x:X) (f:X->real) = f x`;;

(* ------------------------------------------------------------------------- *)
(* The conditions of a mean: locality.                                       *)
(* ------------------------------------------------------------------------- *)

(* locality: a mean depends on the values on s only (encoding) *)
let BEAL_MEAN_LOCAL = prove
 (`!(s:X->bool) m f g.
        beal_mean s m /\ (!x. x IN s ==> f x = g x) ==> m f = m g`,
  ASM_SMT_TAC[beal_mean]);;

(* ------------------------------------------------------------------------- *)
(* Bounded functions.                                                        *)
(* ------------------------------------------------------------------------- *)

(* beal_mean_bdd depends on the values on s only (encoding) *)
let BEAL_MEAN_BDD_CONGR = prove
 (`!(s:X->bool) f g.
        (!x. x IN s ==> f x = g x) /\ beal_mean_bdd s f ==> beal_mean_bdd s g`,
  REWRITE_TAC[beal_mean_bdd] THEN MESON_TAC[]);;

let BEAL_MEAN_BDD_CONST = prove
 (`!(s:X->bool) c. beal_mean_bdd s (\x. c)`,
  ASM_SMT_TAC[beal_mean_bdd]);;

let BEAL_MEAN_BDD_OF_INTERVAL = prove
 (`!(s:X->bool) f a b.
        (!x. x IN s ==> a <= f x) /\ (!x. x IN s ==> f x <= b)
        ==> beal_mean_bdd s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_mean_bdd] THEN
  EXISTS_TAC `max b (--a)` THEN ASM_SMT_TAC[]);;

let BEAL_MEAN_BDD_COMP = prove
 (`!(s:X->bool) (t:Y->bool) f g.
        beal_mean_bdd s f /\ (!y. y IN t ==> g y IN s)
        ==> beal_mean_bdd t (\y. f (g y))`,
  REWRITE_TAC[beal_mean_bdd] THEN MESON_TAC[]);;

let BEAL_MEAN_BDD_ADD = prove
 (`!(s:X->bool) f g.
        beal_mean_bdd s f /\ beal_mean_bdd s g
        ==> beal_mean_bdd s (\x. f x + g x)`,
  REWRITE_TAC[beal_mean_bdd] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:real`) (X_CHOOSE_TAC `b:real`)) THEN
  EXISTS_TAC `a + b` THEN ASM_SMT_TAC[]);;

let BEAL_MEAN_BDD_NEG = prove
 (`!(s:X->bool) f. beal_mean_bdd s f ==> beal_mean_bdd s (\x. --(f x))`,
  REWRITE_TAC[beal_mean_bdd; REAL_ABS_NEG]);;

let BEAL_MEAN_BDD_SUB = prove
 (`!(s:X->bool) f g.
        beal_mean_bdd s f /\ beal_mean_bdd s g
        ==> beal_mean_bdd s (\x. f x - g x)`,
  SIMP_TAC[real_sub; BEAL_MEAN_BDD_ADD; BEAL_MEAN_BDD_NEG]);;

let BEAL_MEAN_BDD_SMUL = prove
 (`!(s:X->bool) f c. beal_mean_bdd s f ==> beal_mean_bdd s (\x. c * f x)`,
  REWRITE_TAC[beal_mean_bdd] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN EXISTS_TAC `abs c * a` THEN
  ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Means.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAN_CONST = prove
 (`!(s:X->bool) m c. beal_mean s m ==> m (\x. c) = c`,
  SIMP_TAC[beal_mean]);;

let BEAL_MEAN_NONNEG = prove
 (`!(s:X->bool) m f.
        beal_mean s m /\ beal_mean_bdd s f /\ (!x. x IN s ==> &0 <= f x)
        ==> &0 <= m f`,
  REWRITE_TAC[beal_mean; beal_mean_bdd] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`) ASSUME_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `c:real` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[REAL_ARITH `abs x <= c ==> x <= c`]);;

let BEAL_MEAN_MONO = prove
 (`!(s:X->bool) m f g.
        beal_mean s m /\ beal_mean_bdd s f /\ beal_mean_bdd s g /\
        (!x. x IN s ==> f x <= g x)
        ==> m f <= m g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (m:(X->real)->real) (\x. g x + -- &1 * f x)` MP_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_NONNEG; BEAL_MEAN_BDD_ADD; BEAL_MEAN_BDD_SMUL];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_mean]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let BEAL_MEAN_LE_CONST = prove
 (`!(s:X->bool) m f c.
        beal_mean s m /\ beal_mean_bdd s f /\ (!x. x IN s ==> f x <= c)
        ==> m f <= c`,
  ASM_SMT_TAC[BEAL_MEAN_MONO; BEAL_MEAN_BDD_CONST; BEAL_MEAN_CONST]);;

let BEAL_MEAN_CONST_LE = prove
 (`!(s:X->bool) m f c.
        beal_mean s m /\ beal_mean_bdd s f /\ (!x. x IN s ==> c <= f x)
        ==> c <= m f`,
  ASM_SMT_TAC[BEAL_MEAN_MONO; BEAL_MEAN_BDD_CONST; BEAL_MEAN_CONST]);;

let BEAL_MEAN_NONEMPTY = prove
 (`!(s:X->bool) m. beal_mean s m ==> ~(s = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`{}:X->bool`; `m:(X->real)->real`; `(\x. &0):X->real`;
                 `(\x. &1):X->real`] BEAL_MEAN_LOCAL) THEN
  ASM_SMT_TAC[BEAL_MEAN_CONST]);;

(* The pushforward along g, a map from s to t, is a mean on t *)
let BEAL_MEAN_MAP = prove
 (`!(s:X->bool) (t:Y->bool) m g.
        beal_mean s m /\ (!x. x IN s ==> g x IN t)
        ==> beal_mean t (beal_mean_map m g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_mean_map] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `c:real` THEN ASM_SIMP_TAC[]]);;

let BEAL_MEAN_MAP_APPLY = prove
 (`!(m:(X->real)->real) (g:X->Y) f. beal_mean_map m g f = m (\x. f (g x))`,
  REWRITE_TAC[beal_mean_map]);;

(* Evaluation at a point of s is a mean *)
let BEAL_MEAN_PURE = prove
 (`!(s:X->bool) x. x IN s ==> beal_mean s (beal_mean_pure x)`,
  SIMP_TAC[beal_mean; beal_mean_pure]);;

(* ------------------------------------------------------------------------- *)
(* Linearity in the forms used under binders.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_MEAN_ADD = prove
 (`!(s:X->bool) m f g. beal_mean s m ==> m (\x. f x + g x) = m f + m g`,
  SIMP_TAC[beal_mean]);;

let BEAL_MEAN_SUB = prove
 (`!(s:X->bool) m f g. beal_mean s m ==> m (\x. f x - g x) = m f - m g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ARITH `f - g:real = f + -- &1 * g`]);;

let BEAL_MEAN_NEG = prove
 (`!(s:X->bool) m f. beal_mean s m ==> m (\x. --(f x)) = --(m f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:X. --(f x)) = (\x. -- &1 * f x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let BEAL_MEAN_MUL = prove
 (`!(s:X->bool) m a f. beal_mean s m ==> m (\x. a * f x) = a * m f`,
  SIMP_TAC[beal_mean]);;

let BEAL_MEAN_SUM = prove
 (`!(s:X->bool) m (k:J->bool) f.
        beal_mean s m /\ FINITE k
        ==> m (\x. sum k (\i. f i x)) = sum k (\i. m (f i))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SUM_CLAUSES; ETA_AX]);;

let BEAL_MEAN_BDD_SUM = prove
 (`!(s:X->bool) (k:J->bool) f.
        FINITE k /\ (!i. i IN k ==> beal_mean_bdd s (f i))
        ==> beal_mean_bdd s (\x. sum k (\i. f i x))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; BEAL_MEAN_BDD_CONST; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[BEAL_MEAN_BDD_ADD]);;

type_invention_error := false;;
