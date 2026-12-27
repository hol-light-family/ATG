(* ========================================================================= *)
(* Inner extensions of positive linear functionals on spaces of test         *)
(* functions on real^N (a shared library file). The tree has no              *)
(* measures; a measure on an open set of real^N is replaced by a positive    *)
(* linear functional on compactly supported continuous functions, and this   *)
(* file provides the integral of other functions against it (its inner       *)
(* extension) with the usual limit theorems. First used by the uniqueness    *)
(* of the Bose measure, RH/rh_pressure_measure_unique.ml.                    *)
(*                                                                           *)
(* Definitions.                                                              *)
(*  - lib_pf_space V: V is a space of tests: it contains 0 and is closed     *)
(*    under sums; its elements are continuous with bounded support; it       *)
(*    contains every continuous h vanishing wherever some f in V vanishes;   *)
(*    every f in V has a bump u in V with 0 <= u <= 1 and u = 1 wherever f   *)
(*    is not 0.                                                              *)
(*  - lib_pf_positive V L: L is additive, homogeneous and positive on V.     *)
(*  - lib_pf_bdd V L f: L is bounded above on the tests g with 0 <= g <= f;  *)
(*    lib_pf_star V L f is the supremum of those L g (for f >= 0 the         *)
(*    integral of f against the measure of L, when finite).                  *)
(*  - lib_pf_ext V L f is lib_pf_star of the positive part of f minus        *)
(*    lib_pf_star of its negative part; it is used on lib_pf_dom V L, the    *)
(*    continuous f such that lib_pf_bdd V L holds for abs f.                 *)
(* Main results, for a test space V and a positive L.                        *)
(*  - LIB_PF_STAR_CHAR characterizes lib_pf_star as a least upper bound;     *)
(*    LIB_PF_STAR_TEST, _MONO, _MONO_LE, _ADD, _ADD3, _SUBADD, _CMUL, _SUB:  *)
(*    the inner extension extends L on nonnegative tests and is monotone,    *)
(*    additive and positively homogeneous on nonnegative functions (the      *)
(*    additivity needs one continuous summand).                              *)
(*  - LIB_PF_EXT_TEST, _ADD, _CMUL, _SUB, _SUM, _ABS, _NONNEG: the           *)
(*    signed extension is linear on lib_pf_dom (closed under                 *)
(*    the same operations: LIB_PF_DOM_ADD, _CMUL, _SUB, _LE, _TEST).         *)
(*  - LIB_PF_STAR_TIGHT: tightness: the inner extension of the part of a     *)
(*    dominating function outside a large ball is small.                     *)
(*  - LIB_PF_STAR_FATOU: Fatou's lemma, and LIB_PF_EXT_DCT: dominated        *)
(*    convergence, both for sequences converging uniformly on bounded sets.  *)
(*  - LIB_PF_CONT_ADD, _SUB, _NEG, _MUL, _CMUL, _CONST, _MIN, _MAX, _ABS,    *)
(*    _EQ: continuity of lifted real functions written as lift o f.          *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 71 of the 74 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let lib_pf_space = new_definition
 `lib_pf_space (V:(real^N->real)->bool) <=>
    (\x. &0) IN V /\
    (!f g. f IN V /\ g IN V ==> (\x. f x + g x) IN V) /\
    (!f. f IN V ==> (lift o f) continuous_on (:real^N) /\
                    bounded {x | ~(f x = &0)}) /\
    (!f h. f IN V /\ (lift o h) continuous_on (:real^N) /\
           (!x. f x = &0 ==> h x = &0) ==> h IN V) /\
    (!f. f IN V ==> ?u. u IN V /\ (!x. &0 <= u x /\ u x <= &1) /\
                        (!x. ~(f x = &0) ==> u x = &1))`;;

let lib_pf_positive = new_definition
 `lib_pf_positive (V:(real^N->real)->bool) (L:(real^N->real)->real) <=>
    (!f g. f IN V /\ g IN V ==> L (\x. f x + g x) = L f + L g) /\
    (!c f. f IN V ==> L (\x. c * f x) = c * L f) /\
    (!f. f IN V /\ (!x. &0 <= f x) ==> &0 <= L f)`;;

let lib_pf_bdd = new_definition
 `lib_pf_bdd (V:(real^N->real)->bool) (L:(real^N->real)->real)
             (f:real^N->real) <=>
    ?M. !g. g IN V /\ (!x. &0 <= g x /\ g x <= f x) ==> L g <= M`;;

let lib_pf_star = new_definition
 `lib_pf_star (V:(real^N->real)->bool) (L:(real^N->real)->real)
              (f:real^N->real) =
    sup (IMAGE L {g | g IN V /\ !x. &0 <= g x /\ g x <= f x})`;;

let lib_pf_ext = new_definition
 `lib_pf_ext (V:(real^N->real)->bool) (L:(real^N->real)->real)
             (f:real^N->real) =
    lib_pf_star V L (\x. max (f x) (&0)) -
    lib_pf_star V L (\x. max (--(f x)) (&0))`;;

let lib_pf_dom = new_definition
 `lib_pf_dom (V:(real^N->real)->bool) (L:(real^N->real)->real)
             (f:real^N->real) <=>
    (lift o f) continuous_on (:real^N) /\
    lib_pf_bdd V L (\x. abs(f x))`;;

(* The instance of a theorem `!V L x1 .. xn. P` at V, L and the given terms. *)

let LIB_PF_INST tms =
  ISPECL (`V:(real^N->real)->bool`::`L:(real^N->real)->real`::tms);;

let LIB_PF_LE_EPS = prove
 (`!a b. (!e. &0 < e ==> a <= b + e) ==> a <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a - b) / &2`) THEN ASM_REAL_ARITH_TAC);;

let LIB_PF_LE_EPS_MUL = prove
 (`!a b c. &0 <= c /\ (!e. &0 < e ==> a <= b + e * c) ==> a <= b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_LE_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (c + &1)`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= e ==> a <= b + y ==> a <= b + e`) THEN
  ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_MUL_SYM;
    REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Elementary consequences of the axioms of a test space.                    *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_SPACE_ZERO = prove
 (`!V:(real^N->real)->bool. lib_pf_space V ==> (\x. &0) IN V`,
  SIMP_TAC[lib_pf_space]);;

let LIB_PF_SPACE_ADD = prove
 (`!V f g:real^N->real.
        lib_pf_space V /\ f IN V /\ g IN V ==> (\x. f x + g x) IN V`,
  SIMP_TAC[lib_pf_space]);;

let LIB_PF_SPACE_CONTINUOUS = prove
 (`!V f:real^N->real.
        lib_pf_space V /\ f IN V ==> (lift o f) continuous_on (:real^N)`,
  SIMP_TAC[lib_pf_space]);;

let LIB_PF_SPACE_SUBORD = prove
 (`!V f h:real^N->real.
        lib_pf_space V /\ f IN V /\ (lift o h) continuous_on (:real^N) /\
        (!x. f x = &0 ==> h x = &0)
        ==> h IN V`,
  ASM_SMT_TAC[lib_pf_space]);;

let LIB_PF_SPACE_BUMP = prove
 (`!V f:real^N->real.
        lib_pf_space V /\ f IN V
        ==> ?u. u IN V /\ (!x. &0 <= u x /\ u x <= &1) /\
                (!x. ~(f x = &0) ==> u x = &1)`,
  ASM_SMT_TAC[lib_pf_space]);;

let LIB_PF_SPACE_SUPPORT = prove
 (`!V f:real^N->real.
        lib_pf_space V /\ f IN V
        ==> ?r. &0 < r /\ !x. ~(f x = &0) ==> norm x <= r`,
  ASM_SMT_TAC[lib_pf_space; BOUNDED_POS]);;

let LIB_PF_SPACE_BOUNDED = prove
 (`!V f:real^N->real.
        lib_pf_space V /\ f IN V ==> ?B. &0 < B /\ !x. abs(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL LIB_PF_SPACE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`lift o (f:real^N->real)`; `cball(vec 0:real^N,r)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPACT_CBALL; CONTINUOUS_ON_SUBSET; LIB_PF_SPACE_CONTINUOUS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL_0; o_THM; NORM_LIFT] THEN
  ASM_SMT_TAC[]);;

let LIB_PF_SPACE_CMUL = prove
 (`!V c f:real^N->real.
        lib_pf_space V /\ f IN V ==> (\x. c * f x) IN V`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_SPACE_SUBORD THEN
  EXISTS_TAC `f:real^N->real` THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
  REWRITE_TAC[GSYM o_DEF] THEN ASM_MESON_TAC[LIB_PF_SPACE_CONTINUOUS]);;

let LIB_PF_SPACE_SUB = prove
 (`!V f g:real^N->real.
        lib_pf_space V /\ f IN V /\ g IN V ==> (\x. f x - g x) IN V`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `x - y = x + -- &1 * y`; LIB_PF_SPACE_ADD;
    LIB_PF_SPACE_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* Elementary consequences for a positive linear functional.                 *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_POS_ADD = prove
 (`!V L f g:real^N->real.
        lib_pf_positive V L /\ f IN V /\ g IN V
        ==> L (\x. f x + g x) = L f + L g`,
  SIMP_TAC[lib_pf_positive]);;

let LIB_PF_POS_CMUL = prove
 (`!V L c f:real^N->real.
        lib_pf_positive V L /\ f IN V ==> L (\x. c * f x) = c * L f`,
  SIMP_TAC[lib_pf_positive]);;

let LIB_PF_POS_NONNEG = prove
 (`!V L f:real^N->real.
        lib_pf_positive V L /\ f IN V /\ (!x. &0 <= f x) ==> &0 <= L f`,
  SIMP_TAC[lib_pf_positive]);;

let LIB_PF_POS_ZERO = prove
 (`!V L. lib_pf_space V /\ lib_pf_positive V L ==> L (\x:real^N. &0) = &0`,
  ASM_SMT_TAC[LIB_PF_POS_CMUL; LIB_PF_SPACE_ZERO]);;

let LIB_PF_POS_SUB = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ f IN V /\ g IN V
        ==> L (\x. f x - g x) = L f - L g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real^N->real) x - g x) = (\x. f x + (\x. --(&1) * g x) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(LIB_PF_INST [`f:real^N->real`; `\x. --(&1) * (g:real^N->real) x`]
    LIB_PF_POS_ADD) THEN
  ASM_SMT_TAC[LIB_PF_SPACE_CMUL; LIB_PF_POS_CMUL]);;

let LIB_PF_POS_MONO = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ f IN V /\ g IN V /\
        (!x. f x <= g x)
        ==> L f <= L g`,
  ASM_SMT_TAC[LIB_PF_POS_NONNEG; LIB_PF_SPACE_SUB; LIB_PF_POS_SUB]);;

let LIB_PF_POS_EQ = prove
 (`!L f g:real^N->real. (!x. f x = g x) ==> L f:real = L g`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM]);;
(* ------------------------------------------------------------------------- *)
(* The inner extension: basic properties of the supremum.                    *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_STAR_UB = prove
 (`!V L f g:real^N->real.
        lib_pf_bdd V L f /\ g IN V /\ (!x. &0 <= g x /\ g x <= f x)
        ==> L g <= lib_pf_star V L f`,
  REWRITE_TAC[lib_pf_bdd; lib_pf_star] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL
   [EXISTS_TAC `M:real` THEN ASM_SIMP_TAC[FORALL_IN_IMAGE; IN_ELIM_THM];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let LIB_PF_STAR_LE = prove
 (`!V L (f:real^N->real) M.
        lib_pf_space V /\ (!x. &0 <= f x) /\
        (!g. g IN V /\ (!x. &0 <= g x /\ g x <= f x) ==> L g <= M)
        ==> lib_pf_star V L f <= M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lib_pf_star] THEN
  MATCH_MP_TAC REAL_SUP_LE THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; IMAGE_EQ_EMPTY] THEN
  ASM_SMT_TAC[MEMBER_NOT_EMPTY; LIB_PF_SPACE_ZERO]);;

let LIB_PF_STAR_APPROX = prove
 (`!V L (f:real^N->real) e.
        lib_pf_space V /\ lib_pf_bdd V L f /\ (!x. &0 <= f x) /\ &0 < e
        ==> ?g. g IN V /\ (!x. &0 <= g x /\ g x <= f x) /\
                lib_pf_star V L f - e < L g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE (L:(real^N->real)->real)
       {g | g IN V /\ !x. &0 <= g x /\ g x <= (f:real^N->real) x}`;
    `lib_pf_star V L (f:real^N->real) - e`] SUP_APPROACH) THEN
  REWRITE_TAC[GSYM lib_pf_star] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY; LIB_PF_SPACE_ZERO];
      UNDISCH_TAC `lib_pf_bdd V L (f:real^N->real)` THEN
      REWRITE_TAC[lib_pf_bdd; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[EXISTS_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let LIB_PF_STAR_CHAR = prove
 (`!V L (f:real^N->real) c.
        lib_pf_space V /\ (!x. &0 <= f x) /\
        (!g. g IN V /\ (!x. &0 <= g x /\ g x <= f x) ==> L g <= c) /\
        (!e. &0 < e
             ==> ?g. g IN V /\ (!x. &0 <= g x /\ g x <= f x) /\ c - e <= L g)
        ==> lib_pf_bdd V L f /\ lib_pf_star V L f = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `lib_pf_bdd V L (f:real^N->real)` ASSUME_TAC THENL
   [REWRITE_TAC[lib_pf_bdd] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN ASM_SMT_TAC[LIB_PF_STAR_LE; LIB_PF_LE_EPS;
    LIB_PF_STAR_UB]);;

let LIB_PF_STAR_NONNEG = prove
 (`!V L f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ lib_pf_bdd V L f /\
        (!x. &0 <= f x)
        ==> &0 <= lib_pf_star V L f`,
  ASM_SMT_TAC[LIB_PF_STAR_UB; LIB_PF_SPACE_ZERO; LIB_PF_POS_ZERO]);;

let LIB_PF_STAR_TEST = prove
 (`!V L g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ g IN V /\ (!x. &0 <= g x)
        ==> lib_pf_bdd V L g /\ lib_pf_star V L g = L g`,
  ASM_SMT_TAC[LIB_PF_STAR_CHAR; LIB_PF_POS_MONO]);;

let LIB_PF_STAR_ZERO = prove
 (`!V L. lib_pf_space V /\ lib_pf_positive V L
         ==> lib_pf_bdd V L (\x:real^N. &0) /\
             lib_pf_star V L (\x:real^N. &0) = &0`,
  ASM_SMT_TAC[LIB_PF_STAR_TEST; LIB_PF_SPACE_ZERO; LIB_PF_POS_ZERO]);;

let LIB_PF_STAR_MONO = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ (!x. &0 <= f1 x /\ f1 x <= f2 x) /\
        lib_pf_bdd V L f2
        ==> lib_pf_bdd V L f1 /\ lib_pf_star V L f1 <= lib_pf_star V L f2`,
  ASM_SMT_TAC[lib_pf_bdd; LIB_PF_STAR_LE; LIB_PF_STAR_UB]);;

let LIB_PF_STAR_EQ = prove
 (`!V L f g:real^N->real.
        (!x. f x = g x)
        ==> (lib_pf_bdd V L f <=> lib_pf_bdd V L g) /\
            lib_pf_star V L f = lib_pf_star V L g /\
            lib_pf_ext V L f = lib_pf_ext V L g /\
            (lib_pf_dom V L f <=> lib_pf_dom V L g)`,
  ASM_SMT_TAC[FUN_EQ_THM]);;

let LIB_PF_STAR_MONO_LE = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ (!x. &0 <= f1 x /\ f1 x <= f2 x) /\
        lib_pf_bdd V L f2
        ==> lib_pf_star V L f1 <= lib_pf_star V L f2`,
  MESON_TAC[LIB_PF_STAR_MONO]);;
(* ------------------------------------------------------------------------- *)
(* Continuity of lifted real functions, in the form lift o f.                *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_CONT_MIN = prove
 (`!f g:real^N->real s.
     (lift o f) continuous_on s /\ (lift o g) continuous_on s
     ==> (lift o (\x. min (f x) (g x))) continuous_on s`,
  REWRITE_TAC[o_DEF; CONTINUOUS_ON_MIN_1]);;

let LIB_PF_CONT_MAX = prove
 (`!f g:real^N->real s.
     (lift o f) continuous_on s /\ (lift o g) continuous_on s
     ==> (lift o (\x. max (f x) (g x))) continuous_on s`,
  REWRITE_TAC[o_DEF; CONTINUOUS_ON_MAX_1]);;

let LIB_PF_CONT_ADD = prove
 (`!f g:real^N->real s.
     (lift o f) continuous_on s /\ (lift o g) continuous_on s
     ==> (lift o (\x. f x + g x)) continuous_on s`,
  REWRITE_TAC[o_DEF; LIFT_ADD; CONTINUOUS_ON_ADD]);;

let LIB_PF_CONT_SUB = prove
 (`!f g:real^N->real s.
     (lift o f) continuous_on s /\ (lift o g) continuous_on s
     ==> (lift o (\x. f x - g x)) continuous_on s`,
  REWRITE_TAC[o_DEF; LIFT_SUB; CONTINUOUS_ON_SUB]);;

let LIB_PF_CONT_NEG = prove
 (`!f:real^N->real s.
     (lift o f) continuous_on s ==> (lift o (\x. --(f x))) continuous_on s`,
  REWRITE_TAC[o_DEF; LIFT_NEG; CONTINUOUS_ON_NEG]);;

let LIB_PF_CONT_MUL = prove
 (`!f g:real^N->real s.
     (lift o f) continuous_on s /\ (lift o g) continuous_on s
     ==> (lift o (\x. f x * g x)) continuous_on s`,
  ASM_SIMP_TAC[o_DEF; LIFT_CMUL; CONTINUOUS_ON_MUL]);;

let LIB_PF_CONT_CONST = prove
 (`!c s. (lift o (\x:real^N. c)) continuous_on s`,
  REWRITE_TAC[o_DEF; CONTINUOUS_ON_CONST]);;

let LIB_PF_CONT_CMUL = prove
 (`!c f:real^N->real s.
     (lift o f) continuous_on s ==> (lift o (\x. c * f x)) continuous_on s`,
  ASM_SMT_TAC[LIB_PF_CONT_MUL; LIB_PF_CONT_CONST]);;

let LIB_PF_CONT_ABS = prove
 (`!f:real^N->real s.
     (lift o f) continuous_on s ==> (lift o (\x. abs(f x))) continuous_on s`,
  REWRITE_TAC[o_DEF; CONTINUOUS_ON_LIFT_ABS]);;

let LIB_PF_CONT_EQ = prove
 (`!f g:real^N->real s.
     (!x. f x = g x) /\ (lift o f) continuous_on s
     ==> (lift o g) continuous_on s`,
  ASM_SMT_TAC[FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Truncations of tests are tests.                                           *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_SPACE_MIN = prove
 (`!V g f:real^N->real.
        lib_pf_space V /\ g IN V /\ (lift o f) continuous_on (:real^N) /\
        (!x. &0 <= f x)
        ==> (\x. min (g x) (f x)) IN V`,
  ASM_SMT_TAC[LIB_PF_SPACE_SUBORD; LIB_PF_CONT_MIN; LIB_PF_SPACE_CONTINUOUS]);;

let LIB_PF_SPACE_POSPART = prove
 (`!V g:real^N->real.
        lib_pf_space V /\ g IN V
        ==> (\x. max (g x) (&0)) IN V /\ (\x. max (--(g x)) (&0)) IN V`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIB_PF_SPACE_SUBORD THEN
  EXISTS_TAC `g:real^N->real` THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
   [MATCH_MP_TAC LIB_PF_CONT_MAX THEN ASM_SMT_TAC[LIB_PF_CONT_CONST; LIB_PF_CONT_NEG;
     LIB_PF_SPACE_CONTINUOUS];
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Additivity and homogeneity of the inner extension.                        *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_STAR_SUBADD = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        (lift o f1) continuous_on (:real^N) /\
        (!x. &0 <= f1 x /\ &0 <= f2 x) /\
        lib_pf_bdd V L f1 /\ lib_pf_bdd V L f2
        ==> lib_pf_bdd V L (\x. f1 x + f2 x) /\
            lib_pf_star V L (\x. f1 x + f2 x) <=
            lib_pf_star V L f1 + lib_pf_star V L f2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:real^N->real.
        g IN V /\ (!x. &0 <= g x /\ g x <= f1 x + f2 x)
        ==> L g <= lib_pf_star V L f1 + lib_pf_star V L f2`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:real^N->real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x. min ((g:real^N->real) x) (f1 x)) IN V /\
      (\x. g x - min (g x) (f1 x)) IN V`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LIB_PF_SPACE_MIN; LIB_PF_SPACE_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `L (g:real^N->real) =
      L (\x. min (g x) (f1 x)) + L (\x. g x - min (g x) (f1 x))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LIB_PF_POS_ADD; LIB_PF_POS_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[LIB_PF_STAR_UB];
    ALL_TAC] THEN
  ASM_SMT_TAC[lib_pf_bdd; LIB_PF_STAR_LE]);;

let LIB_PF_STAR_ADD = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        (lift o f1) continuous_on (:real^N) /\
        (!x. &0 <= f1 x /\ &0 <= f2 x) /\
        lib_pf_bdd V L f1 /\ lib_pf_bdd V L f2
        ==> lib_pf_bdd V L (\x. f1 x + f2 x) /\
            lib_pf_star V L (\x. f1 x + f2 x) =
            lib_pf_star V L f1 + lib_pf_star V L f2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIB_PF_STAR_SUBADD) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  MATCH_MP_TAC LIB_PF_LE_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(LIB_PF_INST [`f1:real^N->real`; `e / &2`] LIB_PF_STAR_APPROX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_HALF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:real^N->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(LIB_PF_INST [`f2:real^N->real`; `e / &2`] LIB_PF_STAR_APPROX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_HALF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:real^N->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(LIB_PF_INST [`\x. (f1:real^N->real) x + f2 x`;
                      `\x. (g1:real^N->real) x + g2 x`] LIB_PF_STAR_UB) THEN
  ASM_SMT_TAC[LIB_PF_SPACE_ADD; LIB_PF_POS_ADD]);;
let LIB_PF_INV_MUL_LE = prove
 (`!c a b. &0 < c ==> (inv c * a <= b <=> a <= c * b)`,
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let LIB_PF_STAR_CMUL = prove
 (`!V L c f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ &0 <= c /\
        (!x. &0 <= f x) /\ lib_pf_bdd V L f
        ==> lib_pf_bdd V L (\x. c * f x) /\
            lib_pf_star V L (\x. c * f x) = c * lib_pf_star V L f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `c = &0` THENL
   [ASM_SIMP_TAC[REAL_MUL_LZERO; LIB_PF_STAR_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LIB_PF_STAR_CHAR THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:real^N->real` THEN STRIP_TAC THEN
    MP_TAC(LIB_PF_INST [`f:real^N->real`; `\x. inv c * (g:real^N->real) x`]
      LIB_PF_STAR_UB) THEN
    ASM_SIMP_TAC[LIB_PF_SPACE_CMUL; LIB_PF_POS_CMUL; LIB_PF_INV_MUL_LE] THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(LIB_PF_INST [`f:real^N->real`; `e / c`] LIB_PF_STAR_APPROX) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real^N->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x. c * (g:real^N->real) x` THEN
    ASM_SIMP_TAC[LIB_PF_SPACE_CMUL; LIB_PF_POS_CMUL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL];
      SUBGOAL_THEN `c * lib_pf_star V L (f:real^N->real) - e =
                    c * (lib_pf_star V L f - e / c)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

let LIB_PF_STAR_SUB = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        (lift o f1) continuous_on (:real^N) /\
        (!x. &0 <= f1 x /\ f1 x <= f2 x) /\ lib_pf_bdd V L f2
        ==> lib_pf_bdd V L (\x. f2 x - f1 x) /\
            lib_pf_star V L (\x. f2 x - f1 x) =
            lib_pf_star V L f2 - lib_pf_star V L f1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`\x. (f2:real^N->real) x - f1 x`; `f2:real^N->real`]
    LIB_PF_STAR_MONO) THEN
  ASM_SMT_TAC[LIB_PF_STAR_ADD; LIB_PF_STAR_EQ; LIB_PF_STAR_MONO]);;

let LIB_PF_STAR_TIGHT = prove
 (`!V L (Fd:real^N->real) e.
        lib_pf_space V /\ lib_pf_positive V L /\
        (lift o Fd) continuous_on (:real^N) /\ (!x. &0 <= Fd x) /\
        lib_pf_bdd V L Fd /\ &0 < e
        ==> ?r. !f. (!x. &0 <= f x /\ f x <= Fd x) /\
                    (!x. norm x <= r ==> f x = &0)
                    ==> lib_pf_bdd V L f /\ lib_pf_star V L f <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`Fd:real^N->real`; `e:real`] LIB_PF_STAR_APPROX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^N->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`] LIB_PF_SPACE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:real` THEN X_GEN_TAC `f:real^N->real` THEN STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`g:real^N->real`; `Fd:real^N->real`] LIB_PF_STAR_SUB) THEN
  ASM_SIMP_TAC[LIB_PF_SPACE_CONTINUOUS] THEN STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`f:real^N->real`; `\x. (Fd:real^N->real) x - g x`]
    LIB_PF_STAR_MONO) THEN
  ASM_SMT_TAC[LIB_PF_STAR_TEST]);;

let LIB_PF_STAR_FATOU = prove
 (`!V L (f:num->real^N->real) f0 M.
        lib_pf_space V /\ lib_pf_positive V L /\
        (!n x. &0 <= f n x) /\ (!n. lib_pf_bdd V L (f n)) /\
        (!n. lib_pf_star V L (f n) <= M) /\ (!x. &0 <= f0 x) /\
        (!r e. &0 < e
               ==> ?N. !n x. N <= n /\ norm x <= r
                             ==> abs(f n x - f0 x) <= e)
        ==> lib_pf_bdd V L f0 /\ lib_pf_star V L f0 <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:real^N->real. g IN V /\ (!x. &0 <= g x /\ g x <= f0 x) ==> L g <= M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:real^N->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`] LIB_PF_SPACE_BUMP) THEN
    MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`] LIB_PF_SPACE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real^N->real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LIB_PF_LE_EPS_MUL THEN
    EXISTS_TAC `(L:(real^N->real)->real) u` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIB_PF_POS_NONNEG THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. max ((g:real^N->real) x - e) (&0)) IN V` ASSUME_TAC THENL
     [MATCH_MP_TAC LIB_PF_SPACE_SUBORD THEN EXISTS_TAC `g:real^N->real` THEN
      ASM_SIMP_TAC[LIB_PF_CONT_MAX; LIB_PF_CONT_SUB; LIB_PF_CONT_CONST;
                   LIB_PF_SPACE_CONTINUOUS] THEN
      GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`;
                   `\x:real^N. (e:real)`] LIB_PF_SPACE_MIN) THEN
    ASM_SIMP_TAC[LIB_PF_CONT_CONST; REAL_LT_IMP_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `L (g:real^N->real) =
      L (\x. max (g x - e) (&0)) + L (\x. min (g x) e)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[LIB_PF_POS_ADD; LIB_PF_POS_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `lib_pf_star V L ((f:num->real^N->real) N)` THEN
      ASM_SMT_TAC[LIB_PF_STAR_UB];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(L:(real^N->real)->real) (\x. e * (u:real^N->real) x)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIB_PF_POS_MONO THEN
        EXISTS_TAC `V:(real^N->real)->bool` THEN
        ASM_SIMP_TAC[LIB_PF_SPACE_CMUL] THEN ASM_SMT_TAC[REAL_LE_MUL];
        ASM_SIMP_TAC[LIB_PF_POS_CMUL; REAL_LE_REFL]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[lib_pf_bdd; LIB_PF_STAR_LE]);;
(* ------------------------------------------------------------------------- *)
(* The signed extension.                                                     *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_MAX_CMUL = prove
 (`!c a. &0 <= c ==> max (c * a) (&0) = c * max a (&0)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= a` THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_ARITH `&0 <= x ==> max x (&0) = x`];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * a <= &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:real`; `--a:real`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `x <= &0 ==> max x (&0) = &0`;
               REAL_ARITH `~(&0 <= a) ==> max a (&0) = &0`; REAL_MUL_RZERO]);;

let LIB_PF_BDD_MONO = prove
 (`!V L f1 f2:real^N->real.
        lib_pf_space V /\ (!x. &0 <= f1 x /\ f1 x <= f2 x) /\
        lib_pf_bdd V L f2
        ==> lib_pf_bdd V L f1`,
  MESON_TAC[LIB_PF_STAR_MONO]);;

let LIB_PF_DOM_PARTS = prove
 (`!V L f:real^N->real.
        lib_pf_space V /\ lib_pf_dom V L f
        ==> (lift o (\x. max (f x) (&0))) continuous_on (:real^N) /\
            (lift o (\x. max (--(f x)) (&0))) continuous_on (:real^N) /\
            (lift o (\x. abs(f x))) continuous_on (:real^N) /\
            lib_pf_bdd V L (\x. max (f x) (&0)) /\
            lib_pf_bdd V L (\x. max (--(f x)) (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_pf_dom] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIB_PF_CONT_MAX; LIB_PF_CONT_CONST; LIB_PF_CONT_NEG;
               LIB_PF_CONT_ABS] THEN
  ASM_SMT_TAC[LIB_PF_BDD_MONO]);;

let LIB_PF_DOM_LE = prove
 (`!V L f (Fd:real^N->real).
        lib_pf_space V /\ (lift o f) continuous_on (:real^N) /\
        (!x. abs(f x) <= Fd x) /\ lib_pf_bdd V L Fd
        ==> lib_pf_dom V L f`,
  ASM_SMT_TAC[lib_pf_dom; LIB_PF_BDD_MONO]);;

let LIB_PF_DOM_NONNEG = prove
 (`!V L f:real^N->real.
        lib_pf_space V /\ (lift o f) continuous_on (:real^N) /\
        (!x. &0 <= f x) /\ lib_pf_bdd V L f
        ==> lib_pf_dom V L f`,
  ASM_SMT_TAC[LIB_PF_DOM_LE]);;

let LIB_PF_DOM_TEST = prove
 (`!V L g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ g IN V
        ==> lib_pf_dom V L g`,
  ASM_SMT_TAC[lib_pf_dom; LIB_PF_SPACE_CONTINUOUS; LIB_PF_STAR_TEST; LIB_PF_SPACE_SUBORD;
    LIB_PF_CONT_ABS]);;

let LIB_PF_DOM_ADD = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        lib_pf_dom V L f /\ lib_pf_dom V L g
        ==> lib_pf_dom V L (\x. f x + g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_pf_dom] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIB_PF_CONT_ADD] THEN
  MP_TAC(LIB_PF_INST [`\x. abs((f:real^N->real) x)`;
                      `\x. abs((g:real^N->real) x)`] LIB_PF_STAR_SUBADD) THEN
  ASM_SMT_TAC[LIB_PF_CONT_ABS; LIB_PF_BDD_MONO]);;

let LIB_PF_DOM_CMUL = prove
 (`!V L c f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ lib_pf_dom V L f
        ==> lib_pf_dom V L (\x. c * f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_pf_dom] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIB_PF_CONT_CMUL] THEN
  MP_TAC(LIB_PF_INST [`abs(c:real)`; `\x. abs((f:real^N->real) x)`]
    LIB_PF_STAR_CMUL) THEN
  ASM_SMT_TAC[LIB_PF_BDD_MONO; REAL_ABS_MUL]);;

let LIB_PF_DOM_SUB = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        lib_pf_dom V L f /\ lib_pf_dom V L g
        ==> lib_pf_dom V L (\x. f x - g x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `x - y = x + -- &1 * y`; LIB_PF_DOM_ADD;
    LIB_PF_DOM_CMUL]);;

let LIB_PF_EXT_NONNEG = prove
 (`!V L f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ (!x. &0 <= f x)
        ==> lib_pf_ext V L f = lib_pf_star V L f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lib_pf_ext] THEN
  ASM_SMT_TAC[LIB_PF_STAR_EQ; LIB_PF_STAR_ZERO]);;

let LIB_PF_EXT_TEST = prove
 (`!V L g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ g IN V
        ==> lib_pf_ext V L g = L g`,
  ASM_SMT_TAC[lib_pf_ext; LIB_PF_SPACE_POSPART; LIB_PF_STAR_TEST; LIB_PF_POS_SUB;
    LIB_PF_POS_EQ]);;

let LIB_PF_STAR_ADD3 = prove
 (`!V L f1 f2 f3:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        (lift o f1) continuous_on (:real^N) /\
        (lift o f2) continuous_on (:real^N) /\
        (!x. &0 <= f1 x /\ &0 <= f2 x /\ &0 <= f3 x) /\
        lib_pf_bdd V L f1 /\ lib_pf_bdd V L f2 /\ lib_pf_bdd V L f3
        ==> lib_pf_bdd V L (\x. f1 x + f2 x + f3 x) /\
            lib_pf_star V L (\x. f1 x + f2 x + f3 x) =
            lib_pf_star V L f1 + lib_pf_star V L f2 + lib_pf_star V L f3`,
  ASM_SMT_TAC[LIB_PF_STAR_ADD]);;

let LIB_PF_EXT_ADD = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        lib_pf_dom V L f /\ lib_pf_dom V L g
        ==> lib_pf_ext V L (\x. f x + g x) =
            lib_pf_ext V L f + lib_pf_ext V L g`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(LIB_PF_INST [t] LIB_PF_DOM_PARTS))
   [`\x. (f:real^N->real) x + g x`; `g:real^N->real`; `f:real^N->real`] THEN
  ASM_SIMP_TAC[LIB_PF_DOM_ADD] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lib_pf_star V L (\x. max ((f:real^N->real) x + g x) (&0) +
                        max (--(f x)) (&0) + max (--(g x)) (&0)) =
    lib_pf_star V L (\x. max (--(f x + g x)) (&0) +
                        max (f x) (&0) + max (g x) (&0))`
  MP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_PF_STAR_ADD3; REAL_ARITH `&0 <= max x (&0)`; lib_pf_ext] THEN
  REAL_ARITH_TAC);;

let LIB_PF_EXT_CMUL = prove
 (`!V L c f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ lib_pf_dom V L f
        ==> lib_pf_ext V L (\x. c * f x) = c * lib_pf_ext V L f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. &0 <= c
        ==> lib_pf_ext V L (\x. c * (f:real^N->real) x) = c * lib_pf_ext V L f`
  (LABEL_TAC "pos") THENL
   [ASM_SIMP_TAC[lib_pf_ext; GSYM REAL_MUL_RNEG; LIB_PF_MAX_CMUL; LIB_PF_STAR_CMUL;
      REAL_ARITH `&0 <= max x (&0)`; LIB_PF_DOM_PARTS] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= c` THEN ASM_SIMP_TAC[] THEN
  REMOVE_THEN "pos" (MP_TAC o SPEC `--c`) THEN
  REWRITE_TAC[lib_pf_ext; REAL_MUL_LNEG; REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC);;

let LIB_PF_EXT_SUB = prove
 (`!V L f g:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\
        lib_pf_dom V L f /\ lib_pf_dom V L g
        ==> lib_pf_ext V L (\x. f x - g x) =
            lib_pf_ext V L f - lib_pf_ext V L g`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `x - y = x + -- &1 * y`; LIB_PF_EXT_ADD;
    LIB_PF_EXT_CMUL; LIB_PF_DOM_CMUL]);;

let LIB_PF_EXT_ABS = prove
 (`!V L f:real^N->real.
        lib_pf_space V /\ lib_pf_positive V L /\ lib_pf_dom V L f
        ==> abs(lib_pf_ext V L f) <= lib_pf_star V L (\x. abs(f x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[lib_pf_ext; REAL_ARITH `abs x = max x (&0) + max (--x) (&0)`] THEN
  ASM_SMT_TAC[LIB_PF_STAR_ADD; LIB_PF_STAR_NONNEG; LIB_PF_DOM_PARTS]);;
(* ------------------------------------------------------------------------- *)
(* Dominated convergence for the extension, for sequences converging         *)
(* uniformly on bounded sets.                                                *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_EXT_DCT = prove
 (`!V L (f:num->real^N->real) f0 Fd.
        lib_pf_space V /\ lib_pf_positive V L /\
        (!n. (lift o f n) continuous_on (:real^N)) /\
        (lift o f0) continuous_on (:real^N) /\
        (lift o Fd) continuous_on (:real^N) /\ lib_pf_bdd V L Fd /\
        (!n x. abs(f n x) <= Fd x) /\ (!x. abs(f0 x) <= Fd x) /\
        (!r e. &0 < e
               ==> ?N. !n x. N <= n /\ norm x <= r
                             ==> abs(f n x - f0 x) <= e)
        ==> ((\n. lib_pf_ext V L (f n)) ---> lib_pf_ext V L f0) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^N. &0 <= Fd x` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
  MP_TAC(LIB_PF_INST [`Fd:real^N->real`; `e / &4`] LIB_PF_STAR_APPROX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^N->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`] LIB_PF_SPACE_BUMP) THEN
  MP_TAC(ISPECL [`V:(real^N->real)->bool`; `g:real^N->real`] LIB_PF_SPACE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real^N->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c = (L:(real^N->real)->real) u` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [ASM_SMT_TAC[LIB_PF_POS_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < e / (&4 * (c + &1)) /\ e / (&4 * (c + &1)) * c < e / &4`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= c ==> &0 < &4 * (c + &1)`;
                 REAL_ARITH `x / y * c = (x * c) / y`; REAL_LT_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = e / (&4 * (c + &1))` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:real`; `d:real`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!m. lib_pf_dom V L ((f:num->real^N->real) m)) /\ lib_pf_dom V L f0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LIB_PF_DOM_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS
   `lib_pf_star V L (\x. abs((f:num->real^N->real) n x - f0 x))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM LIB_PF_EXT_SUB; LIB_PF_EXT_ABS; LIB_PF_DOM_SUB; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(LIB_PF_INST [`g:real^N->real`; `Fd:real^N->real`] LIB_PF_STAR_SUB) THEN
  ASM_SIMP_TAC[LIB_PF_SPACE_CONTINUOUS] THEN STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`&2`; `\x. (Fd:real^N->real) x - g x`]
    LIB_PF_STAR_CMUL) THEN
  ASM_SIMP_TAC[REAL_SUB_LE; REAL_POS; LIB_PF_STAR_TEST] THEN STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`\x. d * (u:real^N->real) x`] LIB_PF_STAR_TEST) THEN
  ASM_SIMP_TAC[LIB_PF_SPACE_CMUL; LIB_PF_POS_CMUL; REAL_LE_MUL;
               REAL_LT_IMP_LE] THEN
  STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`\x. d * (u:real^N->real) x`;
                      `\x. &2 * ((Fd:real^N->real) x - g x)`]
    LIB_PF_STAR_SUBADD) THEN
  ASM_SIMP_TAC[LIB_PF_CONT_CMUL; LIB_PF_SPACE_CONTINUOUS; REAL_LE_MUL;
               REAL_LT_IMP_LE; REAL_POS; REAL_SUB_LE] THEN
  STRIP_TAC THEN
  MP_TAC(LIB_PF_INST [`\x. abs((f:num->real^N->real) n x - f0 x)`;
                      `\x. d * (u:real^N->real) x + &2 * (Fd x - g x)`]
    LIB_PF_STAR_MONO) THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums.                                                              *)
(* ------------------------------------------------------------------------- *)

let LIB_PF_EXT_SUM = prove
 (`!V L (f:A->real^N->real) s.
        lib_pf_space V /\ lib_pf_positive V L /\ FINITE s /\
        (!i. i IN s ==> lib_pf_dom V L (f i))
        ==> lib_pf_dom V L (\x. sum s (\i. f i x)) /\
            lib_pf_ext V L (\x. sum s (\i. f i x)) =
            sum s (\i. lib_pf_ext V L (f i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES] THEN ASM_SMT_TAC[LIB_PF_DOM_TEST; LIB_PF_EXT_TEST;
     LIB_PF_SPACE_ZERO; LIB_PF_POS_ZERO];
    MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT] THEN ASM_SMT_TAC[LIB_PF_EXT_ADD;
      LIB_PF_DOM_ADD]]);;
