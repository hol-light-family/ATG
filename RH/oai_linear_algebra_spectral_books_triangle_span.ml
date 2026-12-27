(* ========================================================================= *)
(* The ear identity for the support functions of the finite configurations   *)
(* of the plane in convex position: the step of the signed decomposition of  *)
(* planar polygons into triangles.                                           *)
(*                                                                           *)
(* The statements are for the plane, real^2.                                 *)
(* The ear identity is                                                       *)
(* OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EAR (used in              *)
(* RH/oai_linear_algebra_spectral_books_minkowski_density.ml): for a         *)
(* finite set in convex position with at least three points there are        *)
(* three distinct points p, a, b of it with                                  *)
(*   support s + support (a,b) = support (s minus p) + support (a,p,b),      *)
(* i.e. cutting off the triangle at p along the diagonal from a to b.        *)
(*                                                                           *)
(* Priority: real (prioritize_real).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/oai_linear_algebra_spectral_books_minkowski_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ear identity for planar configurations in convex position.            *)
(* ------------------------------------------------------------------------- *)

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CRAMER = prove
 (`!x y z:real^2.
        (x$1 * y$2 - x$2 * y$1) % z =
        (z$1 * y$2 - z$2 * y$1) % x + (x$1 * z$2 - x$2 * z$1) % y`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  CONV_TAC REAL_RING);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_DET_TAU = prove
 (`!n w w':real^2.
        (n dot n) * (w$1 * w'$2 - w$2 * w'$1) =
        (n$1 * w'$2 - n$2 * w'$1) * (n dot w) -
        (n$1 * w$2 - n$2 * w$1) * (n dot w')`,
  REWRITE_TAC[DOT_2] THEN CONV_TAC REAL_RING);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_LE_DIV_CROSS = prove
 (`!x y x' y'. &0 < y /\ &0 < y'
               ==> (x / y <= x' / y' <=> x * y' <= x' * y)`,
  MATCH_ACCEPT_TAC RAT_LEMMA4);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_PARALLEL2 = prove
 (`!n w1 w2:real^2.
        w1$1 * w2$2 - w1$2 * w2$1 = &0
        ==> (n dot w2) % w1 = (n dot w1) % w2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; DOT_2] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_DET_TRANS = prove
 (`!w1:real^2 w2:real^2 w:real^2.
        ~(w = vec 0) /\
        w1$1 * w$2 - w1$2 * w$1 = &0 /\ w2$1 * w$2 - w2$2 * w$1 = &0
        ==> w1$1 * w2$2 - w1$2 * w2$1 = &0`,
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CRAMER; VECTOR_MUL_EQ_0]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_NONNEG_SUM_ZERO = prove
 (`!d1 d2 y1 y2. &0 <= d1 /\ &0 <= d2 /\ &0 < y1 /\ &0 < y2 /\
                 d1 * y1 + d2 * y2 = &0
                 ==> d1 = &0 /\ d2 = &0`,
  ASM_SMT_TAC[REAL_LE_MUL; REAL_ENTIRE]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_RAY_LEMMA = prove
 (`!s p q1 q2:real^2 y1 y2.
        p IN s /\ q2 IN s /\ ~(p = q1) /\ ~(q2 = q1) /\
        &0 < y1 /\ y1 <= y2 /\ y2 % (q1 - p) = y1 % (q2 - p)
        ==> q1 IN convex hull (s DELETE q1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `q1:real^2 = (&1 - y1 / y2) % p + (y1 / y2) % q2`
  (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
   [SUBGOAL_THEN `q1 - p:real^2 = (y1 / y2) % (q2 - p)` MP_TAC THENL
     [ASM_SMT_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID; real_div];
      VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[convex; CONVEX_CONVEX_HULL; HULL_INC; REAL_SUB_LE; REAL_LE_LDIV_EQ;
    REAL_LE_DIV]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_SLOPE_BOUND = prove
 (`!D d1 d2 ya yb yx m.
        &0 < D /\ &0 <= d1 /\ &0 <= d2 /\ D <= d1 + d2 /\
        ya <= m /\ yb <= m /\ m < &0 /\ D * yx = d1 * ya + d2 * yb
        ==> yx <= m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `D * yx <= D * m` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LE_TRANS `(d1 + d2) * m` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_ADD_RDISTRIB; REAL_LE_ADD2; REAL_LE_RMUL];
      ONCE_REWRITE_TAC[REAL_ARITH `a * m <= b * m <=> &0 <= (a - b) * --m`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_MAX_IDENTITY = prove
 (`!P A x y. max x y <= A /\ (max x y < P ==> A <= max x y)
             ==> max P A + max x y = A + max x (max P y)`,
  REAL_ARITH_TAC);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EXISTS_MIN = prove
 (`!f:real^2->real s. FINITE s /\ ~(s = {})
                      ==> ?a. a IN s /\ !x. x IN s ==> f a <= f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:real^2->real) s` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;
let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EXISTS_MAX = prove
 (`!f:real^2->real s. FINITE s /\ ~(s = {})
                      ==> ?a. a IN s /\ !x. x IN s ==> f x <= f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:real^2->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  MESON_TAC[]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CARD_LE_3 = prove
 (`!s:A->bool. FINITE s /\ ~(s = {}) /\ CARD s <= 3 ==> ?a b c. s = {a,b,c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) HAS_SIZE 1 \/ s HAS_SIZE 2 \/ s HAS_SIZE 3`
  MP_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE; CARD_EQ_0];
    CONV_TAC(ONCE_DEPTH_CONV HAS_SIZE_CONV) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[SET_RULE `!x:A. {x,x,x} = {x}`; SET_RULE `!x y:A. {x,y,y} = {x,y}`]]);;

let OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EAR = prove
 (`!s:real^2->bool.
        FINITE s /\ 3 <= CARD s /\
        (!x. x IN s ==> ~(x IN convex hull (s DELETE x)))
        ==> ?p a b. p IN s /\ a IN s /\ b IN s /\
                    ~(p = a) /\ ~(p = b) /\ ~(a = b) /\
                    !u. oai_linear_algebra_spectral_books_support s u +
                        oai_linear_algebra_spectral_books_support {a,b} u =
                        oai_linear_algebra_spectral_books_support (s DELETE p) u +
                        oai_linear_algebra_spectral_books_support {a,p,b} u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?p:real^2. p IN s` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY; CARD_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `t = (s:real^2->bool) DELETE p` THEN
  SUBGOAL_THEN `FINITE (t:real^2->bool) /\ 2 <= CARD t` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_DELETE; CARD_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q1 q2:real^2. q1 IN t /\ q2 IN t /\ ~(q1 = q2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `t:real^2->bool` CHOOSE_SUBSET) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV HAS_SIZE_CONV) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:real^2->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`convex hull t:real^2->bool`; `p:real^2`]
    SEPARATING_HYPERPLANE_CLOSED_POINT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CONVEX_CONVEX_HULL; COMPACT_IMP_CLOSED; COMPACT_CONVEX_HULL; FINITE_IMP_COMPACT];
    ALL_TAC] THEN
  REWRITE_TAC[real_gt; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:real^2`; `c:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q:real^2. q IN t ==> &0 < n dot (q - p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DOT_RSUB; HULL_INC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n:real^2 = vec 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DOT_LZERO];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`\q:real^2. (n$1 * (q - p:real^2)$2 - n$2 * (q - p)$1) / (n dot (q - p))`;
    `t:real^2->bool`] th))
   [OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EXISTS_MIN;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_EXISTS_MAX] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bmax"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "amin"))) THEN
  SUBGOAL_THEN
   `!x:real^2. x IN t
        ==> &0 <= (x - p)$1 * (b - p)$2 - (x - p)$2 * (b - p:real^2)$1 /\
            &0 <= (a - p)$1 * (x - p)$2 - (a - p:real^2)$2 * (x - p)$1`
  ASSUME_TAC THENL
 [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    USE_THEN "amin" (MP_TAC o SPEC `x:real^2`) THEN
    USE_THEN "bmax" (MP_TAC o SPEC `x:real^2`) THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_LE_DIV_CROSS;
      OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_DET_TAU; REAL_LE_MUL_EQ; DOT_POS_LT];
 ALL_TAC] THEN
SUBGOAL_THEN
   `&0 < (a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(ASSUME_TAC o SYM)] THEN
    SUBGOAL_THEN
     `!x:real^2. x IN t
        ==> (x - p)$1 * (b - p)$2 - (x - p)$2 * (b - p:real^2)$1 = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a - p:real^2`; `b - p:real^2`; `x - p:real^2`]
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CRAMER) THEN
      ASM_REWRITE_TAC[VECTOR_MUL_LZERO] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\v:real^2. n dot v`) THEN
      ASM_SMT_TAC[DOT_RADD; DOT_RMUL; DOT_RZERO;
        OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_NONNEG_SUM_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(q1 - p)$1 * (q2 - p)$2 - (q1 - p)$2 * (q2 - p:real^2)$1 = &0`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_DET_TRANS; DOT_RZERO];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (ISPEC `n:real^2` OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_PARALLEL2)) THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_RAY_LEMMA];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!q:real^2. q IN t
      ==> (a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1 <=
          ((q - p)$1 * (b - p)$2 - (q - p)$2 * (b - p:real^2)$1) +
          ((a - p)$1 * (q - p)$2 - (a - p)$2 * (q - p:real^2)$1)`
  ASSUME_TAC THENL
 [X_GEN_TAC `q:real^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:real^2 = a` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `q:real^2 = b` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `!x:real^2. x IN s ==> ~(x IN convex hull (s DELETE x))` THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `q:real^2` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `convex hull {p,a,b} SUBSET convex hull (s DELETE (q:real^2))`
    MP_TAC THENL
     [MATCH_MP_TAC HULL_MONO THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CONVEX_HULL_3_ALT; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`((q - p)$1 * (b - p)$2 - (q - p)$2 * (b - p:real^2)$1) /
       ((a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1)`;
      `((a - p)$1 * (q - p)$2 - (a - p)$2 * (q - p:real^2)$1) /
       ((a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1)`] THEN
    REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[];
   MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[];
   REWRITE_TAC[real_div; GSYM REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  ASM_REAL_ARITH_TAC;
   MP_TAC(ISPECL [`a - p:real^2`; `b - p:real^2`; `q - p:real^2`] OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CRAMER) THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `(%) (inv ((a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1))
    :real^2->real^2`) THEN
  ASM_SIMP_TAC[VECTOR_MUL_ASSOC; VECTOR_ADD_LDISTRIB; REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID;
    REAL_ARITH `x / y = inv y * x`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN VECTOR_ARITH_TAC];
 ALL_TAC] THEN
MAP_EVERY EXISTS_TAC [`p:real^2`; `a:real^2`; `b:real^2`] THEN
  SUBGOAL_THEN `a IN s /\ b IN s /\ ~(p = a) /\ ~(p = b:real^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:real^2` THEN
  SUBGOAL_THEN `s = (p:real^2) INSERT t` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p INSERT t) DELETE (p:real^2) = t` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_INSERT; FINITE_INSERT;
               FINITE_SING; NOT_INSERT_EMPTY;
               OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_SING] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_MAX_IDENTITY THEN CONJ_TAC THENL
   [ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_MAX];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_SUPPORT_LE] THEN
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `y <= m <=> y - (u:real^2) dot p <= m - u dot (p:real^2)`] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_SLOPE_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`(a - p)$1 * (b - p)$2 - (a - p)$2 * (b - p:real^2)$1`;
    `(x - p)$1 * (b - p)$2 - (x - p)$2 * (b - p:real^2)$1`;
    `(a - p)$1 * (x - p)$2 - (a - p)$2 * (x - p:real^2)$1`;
    `u dot (a - p:real^2)`; `u dot (b - p:real^2)`] THEN
  ASM_SMT_TAC[DOT_RSUB; OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_TRIANGLE_SPAN_CRAMER; DOT_RADD;
    DOT_RMUL]);;
