(* ========================================================================= *)
(* Adelic Poisson summation, first steps (adelic Fourier analysis).          *)
(* ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE: every adelic Schwartz-Bruhat function  *)
(* is integrable for any additive Haar measure on the adele ring of a number *)
(* field.                                                                    *)
(* The further sections: a Haar measure that gives the adelic box measure    *)
(* one; common denominators of compactly supported functions and the Haar    *)
(* measure of the principal cosets of the integral finite adeles; additive   *)
(* characters of the finite adeles and the Fourier transform of              *)
(* Schwartz-Bruhat functions on them; the Fourier transform of the indicator *)
(* of a principal coset.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 85 of the 123 theorems of this file are kept. *)

needs "FLT/fundomain.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicschwartz.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/heckechar.ml";;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_LINE_BOUND = prove
 (`!(f:real^1->real^2) f' b.
     (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
     ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                 `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM has_vector_derivative];
      X_GEN_TAC `t:real^1` THEN
      MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
        ASM_SMT_TAC[NORM_MUL; NORM_REAL; drop; REAL_LE_LMUL]]];
    DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_PROJ_CONT = prove
 (`!(s:K->bool) (top:A topology) v.
     ARB IN topspace top
     ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:K) IN s` THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:K->A. ARB:A)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_PRODUCT_TOPOLOGY;
      cartesian_product; IN_ELIM_THM; REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
    ASM_MESON_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* Schwartz functions on a mixed space of shape (rpl,cpl): decay, the        *)
(* increment along a line, the coordinate bounds and continuity. The number  *)
(* field forms below are the instances at the infinite places.               *)
(* ------------------------------------------------------------------------- *)

(* A pair of restrictions lies in the carrier of a mixed shape.              *)
let MIXED_SHAPE_RESTRICTION_IN_CARRIER = prove
 (`!(rpl:I->bool) (cpl:I->bool) (f1:I->real) (f2:I->complex).
     (RESTRICTION ((rpl:I->bool)) f1,RESTRICTION
       ((cpl:I->bool)) f2) IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`,
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; cartesian_product; IN_ELIM_THM;
    IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

(* A Schwartz function on a mixed shape is continuous and decays in the      *)
(* sup norm: the lemmas with _AP_ in their names. The derivative along a     *)
(* line x + t e at every t (_MIXED_PATH_HAS_VECTOR_DERIVATIVE) stands here   *)
(* for them.                                                                 *)
let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) g n.
     mixed_shape_admissible rpl cpl /\
         mixed_shape_schwartz rpl cpl g
     ==> ?C. &0 <= C /\
             !x R. x IN ring_carrier(mixed_shape_ring rpl cpl) /\ &0 <= R /\
                   ((?v. v IN rpl /\ R <= abs(FST x v)) \/
                    (?v. v IN cpl /\
                         R <= norm(SND x v)))
                   ==> R pow n * norm(g x) <= C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
   `d:mixed_point list-> mixed_point->complex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:mixed_point list`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:I->real`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  EXISTS_TAC `sum ((rpl:I->bool) UNION
                   (cpl:I->bool)) (\v. abs((b:I->real)
                     v))` THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((b:I->real) v)` THEN
  (CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`{v:I}`;
      `(rpl:I->bool) UNION (cpl:I->bool)`;
      `\v. abs((b:I->real) v)`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
      IN_UNION]])
  THENL
   [TRANS_TAC REAL_LE_TRANS `abs(FST (x:mixed_point) v) pow n *
      norm((g:mixed_point->complex) x)`
                  THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; REAL_POW_LE2];
    TRANS_TAC REAL_LE_TRANS `norm(SND (x:mixed_point) v) pow n *
      norm((g:mixed_point->complex) x)`
                  THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE; REAL_POW_LE2]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_LINE_BOUND = prove
 (`!(f:real^1->real^2) f' b.
     (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
     ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_LINE_BOUND);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_AT_0 = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) a.
   x IN ring_carrier(mixed_shape_ring rpl cpl)
   ==> (RESTRICTION rpl (\v. FST x v + drop (vec 0:real^1) * FST a v),
        RESTRICTION cpl (\v. SND x v + Cx(drop (vec 0:real^1)) * SND a v)) =
          x`,
  SIMP_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
    IN_CARTESIAN_PRODUCT; DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID;
    COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; PAIR_EQ; ETA_AX;
    RESTRICTION_FIXPOINT] THEN REWRITE_TAC[IN] THEN MESON_TAC[]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:mixed_point list->
                  mixed_point->complex) l e x t0.
     (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
              x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> ((\t. d l (RESTRICTION rpl
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION cpl
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring rpl cpl) /\
     x IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> ((\t. d l (RESTRICTION rpl
                      (\v. FST x v + drop t * FST e v),
                    RESTRICTION cpl
                      (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative
          d (CONS e l) (RESTRICTION rpl
                          (\v. FST x v + drop t0 * FST e v),
                        RESTRICTION cpl
                          (\v. SND x v + Cx(drop t0) * SND e v))) (at t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. t - t0`;
    `\s:real^1. (d:mixed_point list->
                 mixed_point->complex) l (RESTRICTION
       ((rpl:I->bool)) (\v. FST (x:mixed_point) v + (drop
               (t0:real^1) + drop s) * FST (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t0 + drop s) * SND e
          v))`;
    `vec 1:real^1`;
    `(d:mixed_point list-> mixed_point->complex) (CONS e
         l) (RESTRICTION ((rpl:I->bool)) (\v. FST (x:mixed_point) v
          + drop (t0:real^1) * FST (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t0) * SND e v))`;
    `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
              REAL_SUB_ADD2] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                   `vec 0:real^1`; `at(t0:real^1)`]
           HAS_VECTOR_DERIVATIVE_SUB) THEN
    ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
      VECTOR_SUB_RZERO];
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:mixed_point list`; `e:mixed_point`;
      `(RESTRICTION ((rpl:I->bool)) (\v. FST (x:mixed_point) v +
               drop (t0:real^1) * FST (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t0) * SND e v))`])
          THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MIXED_SHAPE_RESTRICTION_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION; CX_ADD] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_LINE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:mixed_point list->
                  mixed_point->complex) e x b.
     (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
              x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> ((\t. d l (RESTRICTION rpl
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION cpl
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring rpl cpl) /\
     x IN ring_carrier(mixed_shape_ring rpl cpl) /\
     (!z. z IN ring_carrier(mixed_shape_ring rpl cpl) ==> norm(d [e] z) <= b)
     ==> !t. norm(d [] (RESTRICTION rpl
                          (\v. FST x v + t * FST e v),
                        RESTRICTION cpl
                          (\v. SND x v + Cx t * SND e v)) - d [] x)
             <= b * abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = \t. (RESTRICTION ((rpl:I->bool)) (\v. FST (x:mixed_point) v
               + t * FST (e:mixed_point) v),
             RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx t * SND e v))` THEN
  SUBGOAL_THEN `!t. (P:real->mixed_point) t IN
                    ring_carrier(mixed_shape_ring (rpl:I->bool)
                        (cpl:I->bool))` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[MIXED_SHAPE_RESTRICTION_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:real->mixed_point) (&0) = x` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[REWRITE_RULE[DROP_VEC]
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_AT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t0. ((\t. (d:mixed_point list->
                 mixed_point->complex) []
                   ((P:real->mixed_point)
                      (drop t))) has_vector_derivative
          d [e] (P(drop t0))) (at t0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t0:real^1` THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_HAS_VECTOR_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL
   [`\t:real^1. (d:mixed_point list->
                 mixed_point->complex) []
                   ((P:real->mixed_point)
                       (drop t)):complex`;
    `\t:real^1. (d:mixed_point list->
                 mixed_point->complex) [e]
                   ((P:real->mixed_point)
                        (drop t)):complex`; `b:real`]
                          MIXED_SHAPE_FOURIER_SCHWARTZ_AP_LINE_BOUND) THEN
  ASM_SMT_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_STEP = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:(mixed_point list->mixed_point->complex)) B w0 w1
       v.
     (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
              x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                             RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e
                               v))) has_vector_derivative d (CONS e l) x) (at
                   (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_shape_ring rpl cpl) /\
              (v IN rpl \/ v IN cpl)
              ==> norm(d l x) <= B l v) /\
     w0 IN ring_carrier(mixed_shape_ring rpl cpl) /\ w1 IN
       ring_carrier(mixed_shape_ring rpl cpl) /\
     (v IN rpl \/ v IN cpl) /\
     (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
     ==> norm(d [] w1 - d [] w0) <= B [(RESTRICTION rpl (\u. if u = v then &1
         else &0),
            RESTRICTION cpl (\u. Cx(&0)))] v * abs(FST w1 v - FST w0 v) + B
         [(RESTRICTION rpl (\u. &0),
            RESTRICTION cpl (\u. if u = v then Cx(&1) else Cx(&0)))] v *
              abs(Re(SND w1 v - SND w0 v)) + B [(RESTRICTION rpl (\u. &0),
            RESTRICTION cpl (\u. if u = v then ii else Cx(&0)))] v * abs(Im(SND
              w1 v - SND w0 v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY ABBREV_TAC
   [`e1:mixed_point =
       (RESTRICTION (rpl:I->bool) (\u. if u = v then &1 else &0),
        RESTRICTION (cpl:I->bool) (\u. Cx(&0)))`;
    `e2:mixed_point =
       (RESTRICTION (rpl:I->bool) (\u. &0),
        RESTRICTION (cpl:I->bool) (\u. if u = v then Cx(&1) else Cx(&0)))`;
    `e3:mixed_point =
       (RESTRICTION (rpl:I->bool) (\u. &0),
        RESTRICTION (cpl:I->bool) (\u. if u = v then ii else Cx(&0)))`;
    `u1:mixed_point =
       (RESTRICTION (rpl:I->bool)
         (\u. FST (w0:mixed_point) u +
              (FST (w1:mixed_point) v - FST w0 v) *
              FST (e1:mixed_point) u),
        RESTRICTION (cpl:I->bool)
         (\u. SND w0 u + Cx(FST w1 v - FST w0 v) * SND e1 u))`;
    `u2:mixed_point =
       (RESTRICTION (rpl:I->bool)
         (\u. FST (u1:mixed_point) u +
              Re(SND (w1:mixed_point) v -
                 SND (w0:mixed_point) v) *
              FST (e2:mixed_point) u),
        RESTRICTION (cpl:I->bool)
         (\u. SND u1 u + Cx(Re(SND w1 v - SND w0 v)) * SND e2 u))`;
    `u3:mixed_point =
       (RESTRICTION (rpl:I->bool)
         (\u. FST (u2:mixed_point) u +
              Im(SND (w1:mixed_point) v -
                 SND (w0:mixed_point) v) *
              FST (e3:mixed_point) u),
        RESTRICTION (cpl:I->bool)
         (\u. SND u2 u + Cx(Im(SND w1 v - SND w0 v)) * SND e3 u))`] THEN
  SUBGOAL_THEN
   `(e1:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl) /\
    (e2:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl) /\
    (e3:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl) /\
    (u1:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl) /\
    (u2:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl) /\
    (u3:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
    REWRITE_TAC[MIXED_SHAPE_RESTRICTION_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u3:mixed_point) = w1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(w1:mixed_point) IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))` THEN
    UNDISCH_TAC `!u. ~(u = v) ==> FST
      (w1:mixed_point) u = FST
        (w0:mixed_point) u /\
                                  SND w1 u = SND w0 u` THEN
    MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
    SPEC_TAC(`w1:mixed_point`,`w1:mixed_point`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; mixed_shape_ring; PROD_RING;
      PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
      cartesian_product; IN_ELIM_THM; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`y1:I->real`; `y2:I->complex`] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_UNIQUE; RESTRICTION] THEN
    X_GEN_TAC `u:I` THEN ASM_SMT_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX;
      RE_MUL_CX; IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB];
    ALL_TAC] THEN
  MAP_EVERY (fun (e,x,b,t) ->
    MP_TAC(ISPECL
     [`rpl:I->bool`; `cpl:I->bool`; `d:mixed_point list->mixed_point->complex`;
      e; x; b] MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_LINE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC t) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC) [`e1:mixed_point`,`w0:mixed_point`,
    `(B:mixed_point list->I->real) [e1] v`,
    `FST (w1:mixed_point) v - FST (w0:mixed_point) v`;
    `e2:mixed_point`,`u1:mixed_point`, `(B:mixed_point list->I->real) [e2] v`,
    `Re(SND (w1:mixed_point) v - SND (w0:mixed_point) v)`;
    `e3:mixed_point`,`u2:mixed_point`, `(B:mixed_point list->I->real) [e3] v`,
    `Im(SND (w1:mixed_point) v - SND (w0:mixed_point) v)`] THEN
  ASM_SMT_TAC[NORM_ARITH
   `!a b c x:real^2 w y z.
      norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
      ==> norm(c - x) <= w + y + z`]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_COORD_INDUCT = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:(mixed_point list->mixed_point->complex))
       (B:(mixed_point list->I->real)) (x1:I->real) (x2:I->complex)
    y1 y2.
     (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
              x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                             RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e
                               v))) has_vector_derivative d (CONS e l) x) (at
                   (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_shape_ring rpl cpl) /\
              (v IN rpl \/ v IN cpl)
              ==> norm(d l x) <= B l v) /\
     x1 IN EXTENSIONAL rpl /\ x2 IN EXTENSIONAL cpl /\
     y1 IN EXTENSIONAL rpl /\ y2 IN EXTENSIONAL cpl
     ==> !s. FINITE s
             ==> s SUBSET (rpl UNION cpl)
             ==> norm(d [] (RESTRICTION rpl (\u. if u IN s then y1 u else x1
               u),
         RESTRICTION cpl (\u. if u IN s then y2 u else x2 u)) - d [] (x1,x2))
           <= sum s (\v. B [(RESTRICTION rpl (\u. if u
                   = v then &1 else &0),
               RESTRICTION cpl (\u. Cx(&0)))] v * abs(y1 v - x1 v) + B
             [(RESTRICTION rpl (\u. &0),
               RESTRICTION cpl (\u. if u = v then Cx(&1) else Cx(&0)))] v *
                 abs(Re(y2 v - x2 v)) + B [(RESTRICTION rpl (\u. &0),
               RESTRICTION cpl (\u. if u = v then ii else Cx(&0)))] v *
                 abs(Im(y2 v - x2 v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
    ASM_SMT_TAC[RESTRICTION_FIXPOINT; VECTOR_SUB_REFL; NORM_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:I`; `s:I->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(mixed_point list->mixed_point->complex))`;
        `(B:(mixed_point list->I->real))`;
    `(RESTRICTION ((rpl:I->bool)) (\u. if u IN (s:I->bool) then (y1:I->real) u
      else x1 u),
         RESTRICTION ((cpl:I->bool)) (\u. if u IN s then (y2:I->complex) u else
           x2 u))`;
    `(RESTRICTION ((rpl:I->bool)) (\u. if u IN (v INSERT (s:I->bool)) then
      (y1:I->real) u else x1 u),
         RESTRICTION ((cpl:I->bool)) (\u. if u IN (v INSERT s) then
           (y2:I->complex) u else x2 u))`;
             `v:I`] MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MIXED_SHAPE_RESTRICTION_IN_CARRIER];
      REWRITE_TAC[MIXED_SHAPE_RESTRICTION_IN_CARRIER];
      ASM_REWRITE_TAC[GSYM IN_UNION];
      ASM_SMT_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
  SUBGOAL_THEN `(if v IN (rpl:I->bool) then (y1:I->real) v else ARB) - (if v IN
                rpl then x1 v else ARB) = y1 v - x1 v /\
                (if v IN (cpl:I->bool) then (y2:I->complex) v else ARB) - (if v
                IN cpl then x2 v else ARB) = y2 v - x2 v`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SMT_TAC[NORM_ARITH
   `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                       ==> norm(c - a) <= p + q`]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_COORD = prove
 (`!(rpl:I->bool) (cpl:I->bool) g.
     mixed_shape_admissible rpl cpl /\
         mixed_shape_schwartz rpl cpl g
     ==> ?b1 b2 b3.
           !x y. x IN ring_carrier(mixed_shape_ring rpl cpl) /\ y IN
             ring_carrier(mixed_shape_ring rpl cpl)
                 ==> norm(g y - g x) <= sum (rpl UNION cpl) (\v. b1 v * abs(FST
                      y v - FST x v) + b2 v * abs(Re(SND y v - SND x v)) + b3 v
                           * abs(Im(SND y v - SND x v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN `(d:(mixed_point list->mixed_point->complex))`
        STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
      (cpl:I->bool)) /\
                    (v IN rpl \/ v IN cpl)
                    ==>
                      norm((d:(mixed_point list->
                        mixed_point->complex)) l x) <= b` MP_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
      `(B:(mixed_point list->I->real))`)]
        THEN
  MAP_EVERY EXISTS_TAC
   [`\v:I.
     (B:(mixed_point list->I->real)) [(RESTRICTION ((rpl:I->bool))
       (\u. if u = v then &1 else &0),
                 RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v`;
    `\v:I.
      (B:(mixed_point list->I->real)) [(RESTRICTION ((rpl:I->bool))
        (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then Cx(&1) else
                   Cx(&0)))] v`;
    `\v:I.
      (B:(mixed_point list->I->real)) [(RESTRICTION ((rpl:I->bool))
        (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii else
                   Cx(&0)))] v`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x1:I->real`; `x2:I->complex`;
                       `y1:I->real`; `y2:I->complex`] THEN
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
              IN_UNIV] THEN
  DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
             CONJUNCTS) THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_COORD_INDUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(rpl:I->bool) UNION (cpl:I->bool)`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
  (SUBGOAL_THEN
    `(RESTRICTION ((rpl:I->bool)) (\u. if u IN rpl UNION (cpl:I->bool) then
            (y1:I->real) u else x1 u),
      RESTRICTION cpl (\u. if u IN rpl UNION cpl then (y2:I->complex) u else x2
            u)) = (y1,y2)`
    (fun th -> REWRITE_TAC[th]) THEN
   REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
   MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
    `!(s:B->bool) (f:B->C) g.
       g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
       ==> RESTRICTION s f = g`) THEN
   ASM_SIMP_TAC[IN_UNION]));;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_PROJ_CONT = prove
 (`!(s:K->bool) (top:A topology) v.
     ARB IN topspace top
     ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_PROJ_CONT);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_CONTINUOUS = prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex).
     mixed_shape_admissible rpl cpl /\
         mixed_shape_schwartz rpl cpl g
     ==> continuous_map (mixed_shape_topology rpl cpl,euclidean) g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_COORD)
    THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:I->real`
   (X_CHOOSE_THEN `b2:I->real`
    (X_CHOOSE_THEN `b3:I->real` ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `FINITE((rpl:I->bool) UNION (cpl:I->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[mixed_shape_admissible; FINITE_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclideanreal)
       (\y:mixed_point. FST y v)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:mixed_point. FST y v) = (\z. z v) o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology ((rpl:I->bool)) (\v. euclideanreal)`
       THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_AP_PROJ_CONT THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
      IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclidean)
       (\y:mixed_point. SND y v)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:mixed_point. SND y v) = (\z. z v) o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology ((cpl:I->bool)) (\v. (euclidean:(complex)topology))`
        THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_AP_PROJ_CONT THEN
      REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I x:mixed_point.
      continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclideanreal)
        (\y. (SND y v - SND x v)$1) /\
      continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
        (\y. (SND y v - SND x v)$2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `continuous_map (mixed_shape_topology (rpl:I->bool)
        (cpl:I->bool),euclidean)
       (\y:mixed_point.
          SND y v - SND (x:mixed_point) v)` MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:mixed_point.
      continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclideanreal) (\y. sum (rpl UNION cpl) (\v. b1 v *
             abs(FST y v - FST x v) + b2 v * abs(Re(SND y v - SND x v)) + b3 v
                  * abs(Im(SND y v - SND x v))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_LMUL; CONTINUOUS_MAP_REAL_ABS;
      CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL;
      IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC;
    MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_MIXED_SHAPE]
    THEN
  X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  EXISTS_TAC
   `{y | y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
         sum (rpl UNION cpl) (\v. b1 v * abs(FST y v - FST x v) + b2 v *
                  abs(Re(SND y v - SND (x:mixed_point) v)) + b3 v *
                  abs(Im(SND y v - SND x v))) < r}` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:mixed_point`)
     THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
      TOPSPACE_MIXED_SHAPE];
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
      IM_CX;
                    REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
    ASM_SMT_TAC[dist; NORM_SUB]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_POW_DECAY_ARITH = prove
 (`!(M:real) a C0 C1 n.
     &0 <= M /\ &0 <= a /\ a <= C0 /\ M pow n * a <= C1 /\ &0 <= C1
     ==> (&1 + M) pow n * a <= &2 pow n * (C0 + C1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * max (&1) M) pow n * (a:real)` THEN ASM_SMT_TAC[REAL_POW_LE2;
    REAL_POW_MUL; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_POW_LE]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_SUP_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex) n.
     mixed_shape_admissible rpl cpl /\ mixed_shape_schwartz rpl cpl g
     ==> ?C. !y. y IN topspace(mixed_shape_topology rpl cpl)
                 ==> (&1 + sup({abs(FST y v) | v IN rpl} UNION
                               {norm(SND y w) | w IN cpl}))
                     pow n * norm(g y) <= C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[mixed_shape_admissible; EMPTY_UNION] o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `g:mixed_point->complex`; `0`]
                MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0"))) THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
  X_GEN_TAC `y:mixed_point` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `{abs(FST (y:mixed_point) v) | v IN (rpl:I->bool)}
                UNION {norm(SND y w) | w IN (cpl:I->bool)}` SUP_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                 IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_AP_POW_DECAY_ARITH THEN
  ASM_SMT_TAC[NORM_POS_LE]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_CONTINUOUS = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g`,
  ASM_SMT_TAC[MIXED_SPACE_TOPOLOGY_SHAPE;
    MIXED_SCHWARTZ_SHAPE; NUMBER_FIELD_MIXED_SHAPE;
    MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_CONTINUOUS]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_SUP_DECAY = prove
 (`!(k:A ring) (g:mixed_space_point->complex) n.
     number_field k /\ mixed_schwartz k g
     ==> ?C. !y. y IN topspace(mixed_space_topology k)
                 ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                   UNION
                               {norm(SND y w) | w IN complex_infinite_places
                                 k}))
                     pow n * norm(g y) <= C`,
  ASM_SIMP_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; MIXED_SCHWARTZ_SHAPE;
    NUMBER_FIELD_MIXED_SHAPE;
    MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_SUP_DECAY]);;

let MEASURE_INTEGRABLE_EQ_ON_CARRIER = prove
 (`!m (f:A->complex) g.
     (!x. x IN measure_carrier m ==> f x = g x) /\ measure_integrable m g
     ==> measure_integrable m f`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_CINT_ADD = prove
 (`!m (f:A->complex) g.
     measure_integrable m f /\ measure_integrable m g
     ==> measure_integrable m (\x. f x + g x)`,
  REWRITE_TAC[measure_integrable; VECTOR_ADD_COMPONENT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_CINT_CMUL = prove
 (`!m (f:A->complex) c.
     measure_integrable m f ==> measure_integrable m (\x. c * f x)`,
  ASM_SIMP_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
    GSYM IM_DEF; complex_mul; RE; IM; MEASURE_REAL_INTEGRAL_SUB;
    MEASURE_REAL_INTEGRAL_ADD; MEASURE_REAL_INTEGRAL_LMUL]);;

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_PURE_TENSOR_INTEGRABLE = prove
 (`!(k:A ring) m f.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_pure_tensor k f
     ==> measure_integrable m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_EQ_ON_CARRIER THEN
  EXISTS_TAC
   `\x:adele.
      (g:mixed_space_point->complex)
        (mixed_space_map k (FST x)) *
      (h:finite_adele->complex)(SND x)`
        THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:mixed_space_point->complex`;
                 `CARD(real_infinite_places(k:A ring)) +
                  2 * CARD(complex_infinite_places k) + 1`]
                ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_SUP_DECAY) THEN
  ASM_SMT_TAC[ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT;
    schwartz_bruhat; ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_CONTINUOUS]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of adelic Schwartz-Bruhat functions.                        *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE =
  prove
   (`!(k:A ring) m f.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       f IN adelic_schwartz_bruhat k
       ==> measure_integrable m f`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
        THEN
    SPEC_TAC(`f:adele->complex`, `f:adele->complex`) THEN
    REWRITE_TAC[IN] THEN
    MATCH_MP_TAC(REWRITE_RULE[IN] ADELIC_SCHWARTZ_BRUHAT_INDUCT) THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC
       [ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_PURE_TENSOR_INTEGRABLE];
      REWRITE_TAC[measure_integrable; GSYM COMPLEX_VEC_0; VEC_COMPONENT;
                  MEASURE_REAL_INTEGRAL_ZERO];
      MESON_TAC[ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_CINT_ADD];
      MESON_TAC[ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_CINT_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure of the adelic box:                                           *)
(* a scaled Haar measure is Haar; some Haar                                  *)
(* measure gives the box measure 1.                                          *)
(* ------------------------------------------------------------------------- *)

(* A Haar measure scaled by a positive constant is a Haar measure.           *)
let HAAR_MEASURE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (c:real).
     haar_measure G top m /\ &0 < c
     ==> haar_measure G top (measure_scale c m)`,
  MATCH_ACCEPT_TAC HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_HAARSCALE);;

let ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_BOUND = prove
 (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
     z IN infinite_adele_box k w /\ g IN complex_embeddings k
     ==> norm(z g) <=
         sum {i | i < extension_degree (subfield_generated k {},k) I}
             (\i. norm(g(w i)))`,
  REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
              COMPLEX_NORM_CX] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE]);;

let ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_COMPACT = prove
 (`!(k:A ring) (w:num->A).
     number_field k
     ==> ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `R = sum (complex_embeddings (k:A ring))
     (\g. sum {i | i < extension_degree (subfield_generated k {},k) I}
              (\i. norm((g:A->complex)((w:num->A) i))))` THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
         !g. g IN complex_embeddings k ==> norm(z g) <= (R:real)} CROSS
    integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[adele_topology; COMPACT_IN_CROSS;
      COMPACT_IN_INFINITE_ADELE_BOX; COMPACT_IN_INTEGRAL_FINITE_ADELES;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [infinite_adele_box])
       THEN
    SIMP_TAC[IN_ELIM_THM];
    EXPAND_TAC "R" THEN TRANS_TAC REAL_LE_TRANS `sum {i | i < extension_degree
      (subfield_generated (k:A ring) {},k) I} (\i.
      norm((g:A->complex)((w:num->A) i)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_BOUND];
      MP_TAC(ISPECL
       [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
        `\g:A->complex.
           sum {i | i < extension_degree (subfield_generated (k:A ring)
                                            {},k) I}
               (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                   SUM_POS_LE; NORM_POS_LE]]]);;

let ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_POS = prove
 (`!(k:A ring) (w:num->A) m.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
     ==> adelic_box k w IN measure_finite m /\
         &0 < measure_value m (adelic_box k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w SUBSET ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[adelic_box; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w IN measure_finite m` ASSUME_TAC THENL
   [ASM_SMT_TAC[ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_COMPACT;
     MEASURE_FINITE_SUBSET; BOREL_IN_ADELIC_BOX];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    COUNTABLE_FIELD_OF_FRACTIONS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS]
      THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `ring_carrier (k:A ring)` COUNTABLE_AS_IMAGE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  ANTS_TAC THENL [MESON_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:num->A`) THEN
  REWRITE_TAC[REAL_LT_LE; MEASURE_VALUE_POS] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  UNDISCH_TAC
   `~measure_null m (group_carrier(ring_additive_group(adele_ring
                                    (k:A ring))))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
  EXISTS_TAC
   `UNIONS {left_coset (ring_additive_group(adele_ring (k:A ring)))
             (ring_neg (adele_ring k) (adele_map k ((R:num->A) n)))
             (adelic_box k w) | n IN (:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[measure_null] THEN
    SUBGOAL_THEN
     `adele_map k ((R:num->A) n) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; RING_ADDITIVE_GROUP;
                 RING_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; UNIONS_GSPEC; IN_ELIM_THM;
              IN_UNIV] THEN
  X_GEN_TAC `x:adele`
  THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `?n. (R:num->A) n = y` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING;
    RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `ring_neg (adele_ring k) (adele_map k ((R:num->A) n))` THEN
  EXISTS_TAC `ring_add (adele_ring k) (adele_map k ((R:num->A) n)) x` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `adele_map k (y:A) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG; RING_ADD_LZERO]);;

(* Some Haar measure on the adeles gives the adelic box measure one.         *)
let ADELIC_BOX_HAAR_MEASURE_NORMALIZED =
  prove
   (`!(k:A ring) (w:num->A).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w
       ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                            (adele_topology k) m /\
               adelic_box k w IN measure_finite m /\
               measure_value m (adelic_box k w) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL ADELE_RING_HAAR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:adele measure_space`) THEN
    MP_TAC(SPEC_ALL ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_POS) THEN
    ASM_SMT_TAC[HAAR_MEASURE_SCALE; REAL_LT_INV; MEASURE_SCALE_COMPONENTS;
      REAL_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* Common denominators of compactly supported functions on the finite        *)
(* adeles, and the Haar measure of the cosets                                *)
(* c + d * Ohat of the integral finite adeles.                               *)
(* ------------------------------------------------------------------------- *)

(* A function on the finite adeles with compact support has a common         *)
(* denominator d in the ring of integers for the points of k where it        *)
(* does not vanish.                                                          *)
let FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR = prove
 (`!(k:A ring) (h:finite_adele->complex).
     number_field k /\
     compact_in (finite_adele_topology(ring_of_integers k))
      (finite_adele_topology(ring_of_integers k) closure_of
       {x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
            ~(h x = Cx(&0))})
     ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
             !q. q IN ring_carrier k /\
                 ~(h(finite_adele_map (ring_of_integers k,k) I q) = Cx(&0))
                 ==> ring_mul k d q IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers k) = ring_0(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
    `finite_adele_topology(ring_of_integers(k:A ring)) closure_of
     {x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
          ~((h:finite_adele->complex) x =
            Cx(&0))}`] FINITE_ADELE_COMPACT_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (q:A) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
       THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CLOSURE_OF_SUBSET; TOPSPACE_FINITE_ADELE_TOPOLOGY; I_THM;
    RING_HOMOMORPHISM_MUL;
    FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IMAGE_I]);;

let ADELIC_PURE_TENSOR_PRINCIPAL_SUMMABLE_APS_SCHWARTZ_BRUHAT_BOUNDED = prove
 (`!(top:A topology) (h:A->complex).
     schwartz_bruhat top h ==> ?B. !x. x IN topspace top ==> norm(h x) <= B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN
  ABBREV_TAC `cl = (top:A topology) closure_of
                    {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`
                      THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (\c. {x | x IN topspace top /\ (h:A->complex) x IN {c}}) (:complex)`
     o
   CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [compact_in]) THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c <=> (a /\ b) /\ c`] THEN
  REWRITE_TAC[FINITE_SUBSET_IMAGE; LEFT_AND_EXISTS_THM;
    LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:(A->bool)->bool`; `s:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_SING] THEN
  ASM_SMT_TAC[FINITE_IMP_BOUNDED; bounded; CLOSURE_OF_SUBSET]);;

let TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAP = prove
 (`!(r:A ring) topo a.
        topological_ring r topo /\ ring_unit r a
        ==> homeomorphic_map (topo,topo) (ring_mul r a)`,
  MATCH_ACCEPT_TAC TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP);;

let FINITE_ADELE_MAP_MUL_INTEGRAL_OPEN_SUBGROUP = prove
 (`!(k:A ring) (d:A).
     number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
         k)
     ==> ring_unit (finite_adele_ring(ring_of_integers k))
          (finite_adele_map (ring_of_integers k,k) I d) /\
         IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I d))
               (integral_finite_adeles(ring_of_integers k))
         subgroup_of ring_additive_group(finite_adele_ring(ring_of_integers
             k)) /\
         open_in (finite_adele_topology(ring_of_integers k))
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d))
                 (integral_finite_adeles(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_finite_adeles(ring_of_integers(k:A ring)) SUBSET
                ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
  MP_TAC(SPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
      THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBRING_IMP_SUBGROUP_ADDITIVE) THEN
  ABBREV_TAC `R = finite_adele_ring(ring_of_integers(k:A ring))` THEN
  ABBREV_TAC `a = finite_adele_map (ring_of_integers k,k) I (d:A)` THEN
  SUBGOAL_THEN `ring_unit R (a:finite_adele)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
        THEN
    ASM_SMT_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
      RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(a:finite_adele) IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group R:finite_adele group` THEN
    ASM_SIMP_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG;
      RING_ADD_LDISTRIB];
    ASM_SMT_TAC[HOMEOMORPHIC_MAP_OPENNESS;
      TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAP;
      TOPSPACE_FINITE_ADELE_TOPOLOGY; OPEN_IN_INTEGRAL_FINITE_ADELES;
        TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_OF_INTEGERS_FRACTION_FIELD]]);;

let FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_COSET_IFF = prove
 (`!(k:A ring) (d:A) (x:A) (y:A).
     number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
         k) /\
     x IN ring_carrier(ring_of_integers k) /\
     y IN ring_carrier(ring_of_integers k)
     ==> (finite_adele_map (ring_of_integers k,k) I y IN
          IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                      (finite_adele_map (ring_of_integers k,k) I x)
                      (ring_mul (finite_adele_ring(ring_of_integers k))
                        (finite_adele_map (ring_of_integers k,k) I d) z))
                (integral_finite_adeles(ring_of_integers k)) <=>
          ring_coset (ring_of_integers k)
            (ideal_generated (ring_of_integers k) {d}) x =
          ring_coset (ring_of_integers k)
            (ideal_generated (ring_of_integers k) {d}) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
                (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`; `x:A`;
                 `d:A`; `y:A`] FINITE_ADELE_MAP_IN_INTEGRAL_COSET) THEN
  ASM_REWRITE_TAC[I_THM; RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
               IDEAL_GENERATED_SING_ALT; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k)
          ==> a IN ring_carrier k /\
              ring_neg k a IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_NEG; RING_OF_INTEGERS];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_neg k (a:A)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
  ASM_REWRITE_TAC[] THEN
  RING_TAC);;

let FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_COSET_MEASURE = prove
 (`!(k:A ring)
    (m:finite_adele measure_space)
    (d:A) (c:A).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) m /\
     d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
     c IN ring_carrier k
     ==> IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I c)
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I d) z))
               (integral_finite_adeles(ring_of_integers k)) =
         left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
          (finite_adele_map (ring_of_integers k,k) I c)
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d))
                 (integral_finite_adeles(ring_of_integers k))) /\
         left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
          (finite_adele_map (ring_of_integers k,k) I c)
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d))
                 (integral_finite_adeles(ring_of_integers k))) IN
         measure_sets m /\
         measure_value m
          (left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
              k)))
            (finite_adele_map (ring_of_integers k,k) I c)
            (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                     (finite_adele_map (ring_of_integers k,k) I d))
                   (integral_finite_adeles(ring_of_integers k)))) =
         measure_value m
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d))
                 (integral_finite_adeles(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o;
                o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_LEFT_COSET THEN
  EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; FINITE_ADELE_MAP_MUL_INTEGRAL_OPEN_SUBGROUP]
    THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    RING_OF_INTEGERS_FRACTION_FIELD]);;

let TOPOLOGICAL_GROUP_CLOSURE_OPEN_SUBGROUP_COSET = prove
 (`!(G:A group) (topo:A topology) (h:A->bool) (s:A->bool) (y:A).
     topological_group G topo /\ h subgroup_of G /\ open_in topo h /\
     s SUBSET group_carrier G /\ y IN topo closure_of s
     ==> ?x. x IN s /\ y IN left_coset G x h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CLOSURE_OF]) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `left_coset G (y:A) h`) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[IN_LEFT_COSET_SELF; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES;
      topological_group];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[LEFT_COSETS_EQ; DISJOINT;
    IN_INTER; IN_LEFT_COSET_SELF; topological_group]);;

let FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_INDEX_GEN = prove
 (`!(G:A group) (topo:A topology) (m:A measure_space) (H:A->bool) (K:A->bool)
    (Q:B->bool) (f:B->A).
     haar_measure G topo m /\ K subgroup_of G /\ open_in topo K /\
     H IN measure_finite m /\ FINITE Q /\
     (!X. X IN Q ==> f X IN group_carrier G /\ left_coset G (f X) K SUBSET H)
         /\
     (!X Y. X IN Q /\ Y IN Q /\ f Y IN left_coset G (f X) K ==> X = Y) /\
     (!y. y IN H ==> ?X. X IN Q /\ y IN left_coset G (f X) K)
     ==> measure_value m H = &(CARD Q) * measure_value m K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `H = UNIONS (IMAGE (\X. left_coset G ((f:B->A) X) K) Q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\X. left_coset G ((f:B->A) X) K`;
                 `Q:B->bool`] MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
  ASM_SMT_TAC[MEASURE_FINITE_SUBSET; HAAR_MEASURE_LEFT_COSET;
    DISJOINT_LEFT_COSETS; IN_LEFT_COSET_SELF; SUM_EQ; SUM_CONST]);;

let FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_REP = prove
 (`!(r:A ring) (j:A->bool) (X:A->bool).
     ring_ideal r j /\ X IN ring_carrier(quotient_ring r j)
     ==> (@x. x IN ring_carrier r /\ ring_coset r j x = X) IN ring_carrier r
         /\
         ring_coset r j (@x. x IN ring_carrier r /\ ring_coset r j x = X) =
             X`,
  REPEAT GEN_TAC THEN SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ] THEN
  ASM_SMT_TAC[]);;

let FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_QUOT = prove
 (`!(k:A ring) (d:A) (rep:(A->bool)->A).
     number_field k /\ d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0
         k) /\
     (!X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                             (ideal_generated (ring_of_integers k) {d}))
          ==> rep X IN ring_carrier(ring_of_integers k) /\
              ring_coset (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {d}) (rep X) = X)
     ==> (!X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                 (ideal_generated (ring_of_integers k) {d}))
              ==> finite_adele_map (ring_of_integers k,k) I (rep X) IN
                  group_carrier
                   (ring_additive_group(finite_adele_ring(ring_of_integers
                       k))) /\
                  left_coset
                   (ring_additive_group(finite_adele_ring(ring_of_integers
                       k)))
                   (finite_adele_map (ring_of_integers k,k) I (rep X))
                   (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                            (finite_adele_map (ring_of_integers k,k) I d))
                          (integral_finite_adeles(ring_of_integers k))) SUBSET
                  integral_finite_adeles(ring_of_integers k)) /\
         (!X Y. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                   (ideal_generated (ring_of_integers k) {d}))
                                       /\
                Y IN ring_carrier(quotient_ring (ring_of_integers k)
                                   (ideal_generated (ring_of_integers k) {d}))
                                       /\
                finite_adele_map (ring_of_integers k,k) I (rep Y) IN
                left_coset
                 (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                 (finite_adele_map (ring_of_integers k,k) I (rep X))
                 (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d))
                        (integral_finite_adeles(ring_of_integers k)))
                ==> X = Y) /\
         (!y. y IN integral_finite_adeles(ring_of_integers k)
              ==> ?X. X IN ring_carrier(quotient_ring (ring_of_integers k)
                                 (ideal_generated (ring_of_integers k) {d}))
                                     /\
                      y IN
                      left_coset
                       (ring_additive_group
                         (finite_adele_ring(ring_of_integers k)))
                       (finite_adele_map (ring_of_integers k,k) I (rep X))
                       (IMAGE (ring_mul (finite_adele_ring(ring_of_integers
                           k))
                                (finite_adele_map (ring_of_integers k,k) I d))
                              (integral_finite_adeles(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_MAP_MUL_INTEGRAL_OPEN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier(ring_of_integers k)
          ==> x IN ring_carrier k /\
              finite_adele_map (ring_of_integers k,k) I x IN
              integral_finite_adeles(ring_of_integers k) /\
              finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; IMAGE_I] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `X:A->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o; o_DEF;
      FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_COSET_IFF];
    ALL_TAC] THEN
  X_GEN_TAC `y:finite_adele` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
    `finite_adele_topology(ring_of_integers(k:A ring))`;
    `IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I (d:A)))
           (integral_finite_adeles(ring_of_integers k))`;
    `IMAGE (finite_adele_map (ring_of_integers k,k) I o I)
           (ring_carrier(ring_of_integers(k:A ring)))`; `y:finite_adele`]
      TOPOLOGICAL_GROUP_CLOSURE_OPEN_SUBGROUP_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
       TOPOLOGICAL_RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM;
          RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_CLOSURE]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; o_THM; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `X = ring_coset (ring_of_integers k)
                   (ideal_generated (ring_of_integers k) {d}) (x:A)` THEN
  SUBGOAL_THEN
   `X IN ring_carrier(quotient_ring (ring_of_integers k)
                       (ideal_generated (ring_of_integers k) {d:A}))`
  ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED;
      IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `X:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k)))
     (finite_adele_map (ring_of_integers k,k:A ring) I (rep (X:A->bool)))
     (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I d))
            (integral_finite_adeles(ring_of_integers k))) =
    left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k)))
     (finite_adele_map (ring_of_integers k,k) I (x:A))
     (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
              (finite_adele_map (ring_of_integers k,k) I d))
            (integral_finite_adeles(ring_of_integers k)))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) LEFT_COSETS_EQ w)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC]
      THEN
  REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
  EXISTS_TAC `finite_adele_map (ring_of_integers k,k) I (x:A)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; GSYM IMAGE_o; o_DEF;
      FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_COSET_IFF];
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[RING_ADDITIVE_GROUP]]);;

(* The Haar measure of a principal coset c + d * Ohat of the integral        *)
(* finite adeles (d a nonzero integer of k, c in k) times the absolute       *)
(* norm of the ideal (d) is the measure of Ohat.                             *)
let FINITE_ADELE_PRINCIPAL_COSET_MEASURE =
  prove
   (`!(k:A ring)
      (m:finite_adele measure_space)
      (d:A) (c:A).
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) m /\
       d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
       c IN ring_carrier k
       ==> &(ideal_norm (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {d})) *
           measure_value m
            (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                         (finite_adele_map (ring_of_integers k,k) I c)
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           (finite_adele_map (ring_of_integers k,k) I d) z))
                   (integral_finite_adeles(ring_of_integers k))) =
           measure_value m (integral_finite_adeles(ring_of_integers k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_MAP_MUL_INTEGRAL_OPEN_SUBGROUP) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_COSET_MEASURE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT2(CONJUNCT2 th)])
        THEN
    REWRITE_TAC[ideal_norm] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_INDEX_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `\X. finite_adele_map (ring_of_integers k,k) I
            (@x. x IN ring_carrier(ring_of_integers k) /\
                 ring_coset (ring_of_integers k)
                  (ideal_generated (ring_of_integers k) {d}) x = (X:A->bool))`]
                      THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `d:A`;
      `\X. @x. x IN ring_carrier(ring_of_integers k) /\
               ring_coset (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {d}) x = (X:A->bool)`]
     FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_QUOT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_REP;
       RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[BETA_RULE th]) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure; radon_measure;
       COMPACT_IN_INTEGRAL_FINITE_ADELES;
       RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; RING_OF_INTEGERS_FRACTION_FIELD];
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_SING; EXTENSION;
        IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `d:A`) THEN
      ASM_SIMP_TAC[RING_DIVIDES_REFL]]);;

let FINITE_ADELE_LOCALLY_CONSTANT_COSET_SUM_LCS_COMMON_NONZERO = prove
 (`!(r:A ring) (S:(A->bool)->bool).
     integral_domain r /\ FINITE S /\
     (!P. P IN S ==> ring_ideal r P /\ ~(P = {ring_0 r}))
     ==> ?g. g IN ring_carrier r /\ ~(g = ring_0 r) /\ !P. P IN S ==> g IN P`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_1; integral_domain];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `s:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?a:A. a IN p /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_ideal]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul r (g:A) a` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; IN_RING_IDEAL_LMUL;
               IN_RING_IDEAL_RMUL]);;

let FINITE_ADELE_LOCALLY_CONSTANT_COSET_SUM_LCS_ADIC_MAP_IN_POW = prove
 (`!(r:A ring) j n a.
        noetherian_ring r /\ ring_ideal r j /\ a IN ring_carrier r
        ==> (adic_completion_ring_map r j a IN
             ideal_pow (adic_completion_ring r j)
              (ideal_generated (adic_completion_ring r j)
                (IMAGE (adic_completion_ring_map r j) j)) n <=>
             a IN ideal_pow r j n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `finitely_generated_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[noetherian_ring]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; adic_completion_ring_map;
    RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW]);;

let FINITE_ADELE_FACT_MUL_INTEGRAL_NEIGHBOURHOOD = prove
   (`!k:A ring. number_field k
     ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
             ring_0 (finite_adele_ring (ring_of_integers k)) IN v
             ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                      (ring_of_num (finite_adele_ring (ring_of_integers k))
                                   (FACT n)))
                     (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
    MATCH_ACCEPT_TAC FINITE_ADELE_RING_HAAR_ADH_NBHD);;

let TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT = prove
   (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
       s subring_of r /\ open_in top s /\ compact_in top s
       ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
           open_in top (IMAGE (ring_mul r c) s) /\
           compact_in top (IMAGE (ring_mul r c) s)`,
    MATCH_ACCEPT_TAC RING_UNIT_MUL_IMAGE_OPEN_COMPACT_SUBGROUP);;

let FINITE_ADELE_RING_UNIT_OF_NUM = prove
   (`!(k:A ring) n. number_field k /\ ~(n = 0)
       ==> ring_unit (finite_adele_ring (ring_of_integers k))
                     (ring_of_num (finite_adele_ring (ring_of_integers k))
                         n)`,
    MATCH_ACCEPT_TAC FINITE_ADELE_RING_HAAR_ADH_FA_NUM_UNIT);;

(* ------------------------------------------------------------------------- *)
(* Finite-adele characters: an additive character of the finite adeles is    *)
(* trivial on N! times the integral adeles for some N; the dual set of a     *)
(* global additive character is compact and open; the Fourier transform of a *)
(* Schwartz-Bruhat function on the finite adeles is Schwartz-Bruhat.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL =
  prove
   (`!(k:A ring) f.
       number_field k /\
       (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
              y IN ring_carrier (finite_adele_ring (ring_of_integers k))
              ==> f(ring_add (finite_adele_ring (ring_of_integers k)) x y) =
                  f x * f y) /\
       f(ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
       continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
       ==> ?N. !x. x IN IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                           (ring_of_num (finite_adele_ring (ring_of_integers k))
                             (FACT N)))
                          (integral_finite_adeles (ring_of_integers k))
                   ==> f x = Cx(&1)`,
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring`
      FINITE_ADELE_FACT_MUL_INTEGRAL_NEIGHBOURHOOD) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{x | x IN topspace(finite_adele_topology (ring_of_integers (k:A ring))) /\
           (f:finite_adele->complex) x IN
           ball(Cx(&1),&1)}`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN; OPEN_BALL;
        TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_0; CENTRE_IN_BALL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    ABBREV_TAC
     `G = IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
            (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT N)))
            (integral_finite_adeles (ring_of_integers k))` THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT N)`]
                     TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT)
                     THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
      FINITE_ADELE_RING_UNIT_OF_NUM; FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING;
      OPEN_IN_INTEGRAL_FINITE_ADELES; COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; subgroup_of;
      RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    UNDISCH_TAC `G SUBSET {x | x IN topspace(finite_adele_topology
       (ring_of_integers (k:A ring))) /\
       (f:finite_adele->complex) x IN
       ball(Cx(&1),&1)}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL; dist] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `IMAGE (f:finite_adele ->complex) G`
                       COMPLEX_NO_SMALL_SUBGROUPS)
                       THEN
    ANTS_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN MESON_TAC[]] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_MESON_TAC[]]
          THEN
    REWRITE_TAC[subgroup_of;
      UNIT_GROUP_COMPLEX_RING;
                SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM; FORALL_IN_IMAGE_2] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[COMPLEX_SUB_RZERO; COMPLEX_NORM_CX];
      ASM_SMT_TAC[IN_IMAGE];
      X_GEN_TAC `x:finite_adele` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg (finite_adele_ring (ring_of_integers (k:A ring)))
                           x` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `x IN ring_carrier (finite_adele_ring (ring_of_integers
                      (k:A ring)))` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]
                          THEN
      MATCH_MP_TAC(COMPLEX_FIELD `a * b = Cx(&1) ==> inv a = b`) THEN
      SUBGOAL_THEN
       `(f:finite_adele->complex)
        (ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
          (ring_neg (finite_adele_ring (ring_of_integers k)) x) x) =
        f(ring_neg (finite_adele_ring (ring_of_integers k)) x) * f x`
      MP_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LNEG] THEN CONV_TAC COMPLEX_RING;
      ASM_SMT_TAC[IN_IMAGE]]);;

let RING_SUB_MUL_UNIT_FACTOR_RULE = RING_RULE
 `ring_mul (r:B ring) e ei = ring_1 r
  ==> ring_sub r a (ring_mul r e q) = ring_mul r e (ring_sub r (ring_mul r ei
      a) q)`;;

let FINITE_ADELE_FACT_COSET_PRINCIPAL = prove
 (`!(k:A ring) N a.
     number_field k /\ a IN ring_carrier (finite_adele_ring (ring_of_integers
         k))
     ==> ?q. q IN ring_carrier k /\
             ring_sub (finite_adele_ring (ring_of_integers k)) a
               (finite_adele_map (ring_of_integers k,k) I q) IN
             IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                     (ring_of_num (finite_adele_ring (ring_of_integers k))
                       (FACT N)))
                   (integral_finite_adeles (ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> finite_adele_map (ring_of_integers k,k) I x IN
            ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = ring_of_num (k:A ring) (FACT N)` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)` STRIP_ASSUME_TAC
      THENL
   [ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; number_field; DIVIDES_ZERO;
     FACT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring (ring_of_integers k))
      (finite_adele_map (ring_of_integers k,k) I e)
      (finite_adele_map (ring_of_integers k,k) I (ring_inv k e)) =
    ring_1 (finite_adele_ring (ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `finite_adele_map (ring_of_integers k,k) I (ring_mul k (e:A) (ring_inv k
         e))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
    `ring_mul (finite_adele_ring (ring_of_integers k))
       (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a`]
    FINITE_ADELE_APPROXIMATION) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k (e:A) q` THEN
  ASM_SIMP_TAC[RING_MUL; IN_IMAGE] THEN
  EXISTS_TAC
   `ring_sub (finite_adele_ring (ring_of_integers k))
     (ring_mul (finite_adele_ring (ring_of_integers k))
       (finite_adele_map (ring_of_integers k,k) I (ring_inv k (e:A))) a)
     (finite_adele_map (ring_of_integers k,k) I q)` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
    RING_SUB_MUL_UNIT_FACTOR_RULE) THEN
  ASM_SIMP_TAC[RING_INV]);;

let INFINITE_ADELE_TOPOLOGY_TOPSPACE = prove
 (`!(l:B ring). topspace(infinite_adele_topology l) =
                ring_carrier(infinite_adele_ring l)`,
  MATCH_ACCEPT_TAC TOPSPACE_INFINITE_ADELE_TOPOLOGY);;

let ADELE_CHARACTER_FINITE_PART =
  prove
 (`!(k:A ring) psi.
     number_field k /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     psi(ring_0(adele_ring k)) = Cx(&1) /\
     continuous_map (adele_topology k,euclidean) psi
     ==> (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
                y IN ring_carrier (finite_adele_ring (ring_of_integers k))
                ==> psi(ring_0(infinite_adele_ring k),
                        ring_add (finite_adele_ring (ring_of_integers k)) x
                            y) =
                    psi(ring_0(infinite_adele_ring k),x) *
                    psi(ring_0(infinite_adele_ring k),y)) /\
         psi(ring_0(infinite_adele_ring k),
             ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
         continuous_map (finite_adele_topology (ring_of_integers k),euclidean)
           (\a. psi(ring_0(infinite_adele_ring k),a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; adele_ring; PROD_RING;
      IN_CROSS]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD_LZERO; RING_0];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CONTINUOUS_MAP_SECTION; adele_topology;
      INFINITE_ADELE_TOPOLOGY_TOPSPACE; RING_0]]);;

let TOPOLOGICAL_RING_OPEN_IN_ADD_STABLE = prove
 (`!(r:A ring) top d u.
     topological_ring r top /\ d SUBSET ring_carrier r /\
     open_in top u /\ ring_0 r IN u /\
     (!x y. x IN d /\ y IN u ==> ring_add r x y IN d)
     ==> open_in top d`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  EXISTS_TAC `{y:A | y IN topspace top /\ ring_sub r y x IN u}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (top,top) (\y. ring_sub r y (x:A))` ASSUME_TAC
      THENL
   [SUBGOAL_THEN `(\y. ring_sub r y (x:A)) =
                  (\z. ring_add r (FST z) (SND z)) o (\y. y,ring_neg r x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ring_sub]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
      CONTINUOUS_MAP_CONST; RING_NEG];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE];
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB_REFL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add r x (ring_sub r y x) IN (d:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) x (ring_sub r y x) = y`]]]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_OPEN_FA = prove
 (`!(k:A ring) (f:finite_adele->complex).
     number_field k /\
     (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
         (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
             (ring_of_integers (k:A ring)))
            ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                x y) = f x * f y) /\
     f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
     continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
     ==> open_in (finite_adele_topology (ring_of_integers k))
          {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
              (k:A ring))) /\
               !z. z IN (integral_finite_adeles (ring_of_integers
                   (k:A ring))) ==> f(ring_mul (finite_adele_ring
                       (ring_of_integers (k:A ring))) w z) = Cx(&1)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
          `(integral_finite_adeles (ring_of_integers (k:A ring)))`;
              `(ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                  (FACT N))`]
    TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
    FINITE_ADELE_RING_UNIT_OF_NUM; FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING;
    OPEN_IN_INTEGRAL_FINITE_ADELES; COMPACT_IN_INTEGRAL_FINITE_ADELES;
    RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; subgroup_of;
    RING_ADDITIVE_GROUP; RING_OF_INTEGERS_FRACTION_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
      THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC TOPOLOGICAL_RING_OPEN_IN_ADD_STABLE
    THEN
  EXISTS_TAC `(finite_adele_ring (ring_of_integers (k:A ring)))` THEN
      ASM_SMT_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_ADD;
        RING_ADD_RDISTRIB; RING_MUL; COMPLEX_MUL_LID; IN_IMAGE; RING_MUL_ASSOC;
        RING_OF_NUM; RING_OF_INTEGERS_FRACTION_FIELD]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CLOSED_FA = prove
 (`!(k:A ring) (f:finite_adele->complex).
     number_field k /\
     (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
            y IN ring_carrier (finite_adele_ring (ring_of_integers k))
            ==> f(ring_add (finite_adele_ring (ring_of_integers k)) x y) =
                f x * f y) /\
     f(ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
     continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
     ==> closed_in (finite_adele_topology (ring_of_integers k))
          {w | w IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
               !z. z IN integral_finite_adeles (ring_of_integers k)
                   ==> f(ring_mul (finite_adele_ring (ring_of_integers k))
                          w z) = Cx(&1)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP
    FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_OPEN_FA th) THEN MP_TAC th)
  THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "add") STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
  THEN
  REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\
        (f:finite_adele->complex) y =
        Cx(&1)
        ==> f(ring_neg (finite_adele_ring (ring_of_integers k)) y) = Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_ADD_RNEG; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC
   `ring_additive_group(finite_adele_ring (ring_of_integers (k:A ring)))` THEN
  ASM_SIMP_TAC[REWRITE_RULE[TOPOLOGICAL_RING_ADDITIVE_GROUP]
    TOPOLOGICAL_RING_FINITE_ADELE_RING; subgroup_of; RING_ADDITIVE_GROUP;
    SUBSET; IN_ELIM_THM; RING_NEG; RING_ADD; RING_MUL; RING_MUL_LZERO;
    RING_MUL_LNEG; RING_ADD_RDISTRIB; COMPLEX_MUL_LID]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_TRACE_INTEGER = prove
 (`!(k:A ring) x.
     number_field k /\ x IN ring_carrier k /\
     integer(sum (complex_embeddings k) (\g. Re(g x)))
     ==> algebra_trace (subfield_generated k {},k) I x IN
         ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `tx = algebra_trace (subfield_generated (k:A ring) {},k) (I:A->A)
       x` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`]
      COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `tx:A`]
    COMPLEX_EMBEDDINGS_PRIME_SUBFIELD_REAL) THEN
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; real; RE_VSUM; FINITE_COMPLEX_EMBEDDINGS;
    RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; COMPLEX_EQ; RE_CX;
    IM_CX; int_tybij; RING_OF_INT; RING_OF_INT_IN_RING_OF_INTEGERS;
      ALGEBRA_TRACE_NORM_IN_CARRIER; NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS;
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CODIFF = prove
 (`!(k:A ring) psi r.
     number_field k /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     r IN ring_carrier k /\
     (!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
          ==> psi(ring_0(infinite_adele_ring k),ring_mul (finite_adele_ring
              (ring_of_integers (k:A ring))) (finite_adele_map
                  (ring_of_integers (k:A ring),k) (I:A->A) r) z) = Cx(&1))
     ==> r IN number_field_codifferent (subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_TRACE_INTEGER THEN
    ASM_SIMP_TAC[RING_MUL] THEN
  ABBREV_TAC `x = ring_mul k r (s:A)` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,infinite_adele_ring k)
                  (infinite_adele_map (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN `infinite_adele_map k (x:A) IN
      ring_carrier(infinite_adele_ring k) /\
                finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x
                    IN ring_carrier (finite_adele_ring (ring_of_integers
                        (k:A ring))) /\ finite_adele_map (ring_of_integers
                            (k:A ring),k) (I:A->A) r IN ring_carrier
                            (finite_adele_ring (ring_of_integers (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
       THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `psi(infinite_adele_map k (x:A),ring_0 (finite_adele_ring
      (ring_of_integers (k:A ring)))) = Cx(&1)` MP_TAC THENL
   [SUBGOAL_THEN `psi(adele_map k (x:A)) = Cx(&1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[adele_map] THEN
    SUBGOAL_THEN
     `(infinite_adele_map k (x:A),finite_adele_map (ring_of_integers
         (k:A ring),k) (I:A->A) x) =
      ring_add (adele_ring k) (infinite_adele_map k x,ring_0
          (finite_adele_ring (ring_of_integers (k:A ring))))
                              (ring_0(infinite_adele_ring k),finite_adele_map
                            (ring_of_integers (k:A ring),k) (I:A->A) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[adele_ring; PROD_RING; RING_ADD_RZERO; RING_ADD_LZERO];
      ALL_TAC] THEN
    ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; COMPLEX_MUL_RID;
      RING_HOMOMORPHISM_MUL; FINITE_ADELE_MAP_INTEGRAL; IMAGE_I];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `sum (complex_embeddings k) (\g. Re(infinite_adele_map k (x:A)
      g)) =
                sum (complex_embeddings k) (\g. Re(g x))` SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[CEXP_EQ_1; complex_mul; RE; IM; RE_CX; IM_CX; RE_II; IM_II] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `sum (complex_embeddings (k:A ring)) (\g. Re(g x)) = n`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  MP_TAC PI_NZ THEN CONV_TAC REAL_RING);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_BOUNDED = prove
 (`!(k:A ring) psi.
     number_field k /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     psi(ring_0(adele_ring k)) = Cx(&1) /\
     continuous_map (adele_topology k,euclidean) psi /\
     (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g)))))
     ==> ?c. ring_unit (finite_adele_ring (ring_of_integers (k:A ring))) c /\
             {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                 (k:A ring))) /\
                  !z. z IN (integral_finite_adeles (ring_of_integers
                      (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                          (k:A ring)),ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) w z) = Cx(&1)}
             SUBSET IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                 (k:A ring))) c) (integral_finite_adeles (ring_of_integers
                     (k:A ring)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELE_CHARACTER_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\a.
      (psi:adele->complex)(ring_0(infinite_adele_ring
              (k:A ring)),a)`]
    FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N"))
      THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
      `I:A->A`]
    NUMBER_FIELD_CODIFFERENT_FRACTIONAL) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
    RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
    CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D")))) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
       `I:A->A`]
      RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; ring_homomorphism;
      SUBSET; FORALL_IN_IMAGE; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
  SUBGOAL_THEN `(integral_finite_adeles (ring_of_integers (k:A ring))) SUBSET
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
          ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
      ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)`
          ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; FIELD_UNIT;
      NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  EXISTS_TAC `ring_inv (finite_adele_ring (ring_of_integers (k:A ring)))
      ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)` THEN
          ASM_SIMP_TAC[RING_UNIT_INV; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
          X_GEN_TAC `w:finite_adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W")) THEN
  EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
      ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) w` THEN
          CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `w:finite_adele`]
        FINITE_ADELE_FACT_COSET_PRINCIPAL)
          THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u:finite_adele` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(u:finite_adele) IN
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
          ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
        ==> psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
            (finite_adele_ring (ring_of_integers (k:A ring))) (ring_sub
                (finite_adele_ring (ring_of_integers (k:A ring))) w
                    ((finite_adele_map (ring_of_integers (k:A ring),k)
                        (I:A->A)) q0)) z) = Cx(&1)`
  (LABEL_TAC "S") THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_MUL_ASSOC; RING_OF_NUM; IN_SUBRING_MUL;
      INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) ==>
       psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul (finite_adele_ring
           (ring_of_integers (k:A ring))) ((finite_adele_map
               (ring_of_integers (k:A ring),k) (I:A->A)) q0) z) = Cx(&1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:finite_adele` THEN
       DISCH_TAC THEN
    SUBGOAL_THEN `psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
        (finite_adele_ring (ring_of_integers (k:A ring))) w z) = Cx(&1)`
            MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) w z =
      ring_add (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
          (finite_adele_ring (ring_of_integers (k:A ring)))
              ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
                  q0) z)
        (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) (ring_sub
            (finite_adele_ring (ring_of_integers (k:A ring))) w
                ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
                    q0)) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (w:B) j z. w IN ring_carrier r /\ j IN ring_carrier r /\
                      z IN ring_carrier r
          ==> ring_mul r w z =
              ring_add r (ring_mul r j z) (ring_mul r (ring_sub r w j) z)`)
                  THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`; `q0:A`]
            FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CODIFF) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul (k:A ring) d q0 IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [USE_THEN "D" (MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
       ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) w =
    ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
        ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))
            (ring_mul k d q0))
      (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
          ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)
        (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
            (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                (FACT N)) u))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(finite_adele_ring (ring_of_integers
       (k:A ring)))`; `(finite_adele_map (ring_of_integers (k:A ring),k)
           (I:A->A))`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC(RING_RULE
     `!r (w:B) j e m. w IN ring_carrier r /\ j IN ring_carrier r /\
                      e IN ring_carrier r /\ m IN ring_carrier r /\
                      ring_sub r w j = m
        ==> ring_mul r e w =
            ring_add r (ring_mul r e j) (ring_mul r e m)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_SUBRING_ADD; INTEGRAL_FINITE_ADELES_SUBRING;
    FINITE_ADELE_MAP_INTEGRAL; RING_MUL; IMAGE_I; IN_SUBRING_MUL;
    IN_SUBRING_NUM]);;

let FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN =
  prove
   (`!(k:A ring) psi.
       number_field k /\
       adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g)))))
       ==> open_in (finite_adele_topology (ring_of_integers k))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                         (k:A ring)),ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) w z) = Cx(&1)} /\
           compact_in (finite_adele_topology (ring_of_integers k))
            {w | w IN ring_carrier (finite_adele_ring (ring_of_integers
                (k:A ring))) /\
                 !z. z IN (integral_finite_adeles (ring_of_integers
                     (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                         (k:A ring)),ring_mul (finite_adele_ring
                             (ring_of_integers (k:A ring))) w z) = Cx(&1)}`,
    REWRITE_TAC[adelic_additive_character] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SMT_TAC[ADELE_CHARACTER_FINITE_PART;
      FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_OPEN_FA;
      FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_CLOSED_FA;
      FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN_AP_DUAL_BOUNDED;
      CLOSED_COMPACT_IN; TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT;
      TOPOLOGICAL_RING_FINITE_ADELE_RING; INTEGRAL_FINITE_ADELES_SUBRING;
      OPEN_IN_INTEGRAL_FINITE_ADELES; COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS;
      RING_OF_INTEGERS_FRACTION_FIELD]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_ADH_FACT_SUC_IMAGE = prove
   (`!(r:A ring) s n. s subring_of r
       ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
           IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
    ASM_SMT_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; subring_of; FACT;
      RING_OF_NUM_MUL; RING_MUL_ASSOC; IN_SUBRING_NUM]);;

let RING_ADD_SUB_CANCEL_RULE = RING_RULE
  `ring_add (r:B ring) x (ring_sub r b x) = b`;;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID2 = RING_RULE
  `ring_sub (r:B ring) b c = ring_add r (ring_sub r b a) (ring_sub r a c)`;;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID3 = RING_RULE
  `ring_sub (r:B ring) x y = ring_neg r (ring_sub r y x)`;;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_FA_G_MONO = prove
 (`!(k:A ring) m n.
     m <= n
     ==> IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                 (ring_of_num (finite_adele_ring (ring_of_integers k))
                   (FACT n)))
               (integral_finite_adeles (ring_of_integers k)) SUBSET
         IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                 (ring_of_num (finite_adele_ring (ring_of_integers k))
                   (FACT m)))
               (integral_finite_adeles (ring_of_integers k))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
  INDUCT_TAC THEN
  ASM_SMT_TAC[FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_ADH_FACT_SUC_IMAGE;
    INTEGRAL_FINITE_ADELES_SUBRING]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_SB_UNIFORM_GENERIC = prove
 (`!(R:B ring) top (G:num->B->bool) (h:B->complex).
     topological_ring R top /\
     (!n. G n SUBSET ring_carrier R /\ ring_0 R IN G n /\
          (!x. x IN G n ==> ring_neg R x IN G n) /\
          (!x y. x IN G n /\ y IN G n ==> ring_add R x y IN G n) /\
          open_in top (G n)) /\
     (!m n. m <= n ==> G n SUBSET G m) /\
     (!v. open_in top v /\ ring_0 R IN v ==> ?n. G n SUBSET v) /\
     (!s. open_in top {x | x IN ring_carrier R /\ h x IN s}) /\
     compact_in top
      (top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))})
     ==> ?N. !x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                   ring_sub R y x IN G N ==> h y = h x`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ABBREV_TAC
   `K = top closure_of {x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `topspace top = ring_carrier(R:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN K ==> x IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier R
        ==> ?n. !z. z IN (G:num->B->bool) n ==> h(ring_add R a z) =
            (h:B->complex) a`
  MP_TAC THENL
   [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{z | z IN ring_carrier R /\
           ring_add R a z IN
           {x | x IN ring_carrier R /\ (h:B->complex) x IN {h a}}}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\z:B. ring_add R (a:B) z`; `top:B topology`;
                       `top:B topology`;
                       `{x | x IN ring_carrier R /\ (h:B->complex) x IN {h
                           a}}`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
        REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
        ASM_SIMP_TAC[RING_0; RING_ADD_RZERO]];
      ASM_SMT_TAC[]];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:B->num`)] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\a. {y | y IN ring_carrier R /\
                    ring_sub R y a IN (G:num->B->bool)(n a)}) K`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier R` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`\y:B. ring_sub R y (a:B)`; `top:B topology`;
                     `top:B topology`; `(G:num->B->bool)(n(a:B))`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN EXISTS_TAC `a:B` THEN
      ASM_SMT_TAC[RING_SUB_REFL]];
    DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\a. {y | y IN ring_carrier R /\ ring_sub R y a IN (G:num->B->bool)(n
       a)}`;
    `K:B->bool`; `V:(B->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `IMAGE (n:B->num) fs` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N:num` THEN
  SUBGOAL_THEN
   `!a b. a IN K /\ b IN ring_carrier R /\
          ring_sub R b a IN (G:num->B->bool) N ==> (h:B->complex) b = h a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?c. c IN fs /\ ring_sub R a c IN (G:num->B->bool)(n c)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `K SUBSET UNIONS (IMAGE (\a. {y | y IN ring_carrier R /\
          ring_sub R y a IN (G:num->B->bool)(n a)}) fs)` THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier R /\ (a:B) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub R b c IN (G:num->B->bool)(n(c:B))` ASSUME_TAC THENL
     [MP_TAC(INST [`R:B ring`,`r:B ring`]
             FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID2) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add R c (ring_sub R a c) = (a:B) /\
                  ring_add R c (ring_sub R b c) = (b:B)`
    (fun th -> MP_TAC th) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(GEN_ALL
       RING_ADD_SUB_CANCEL_RULE) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (fun th1 -> SUBST1_TAC(SYM th1))
                  (fun th2 -> SUBST1_TAC(SYM th2)))] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID3;
    CLOSURE_OF_SUBSET]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_FA_SB_UNIFORM = prove
 (`!(k:A ring) h.
     number_field k /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
     ==> ?N. !x y.
          x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
          y IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
          ring_sub (finite_adele_ring (ring_of_integers k)) y x IN
          IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                  (ring_of_num (finite_adele_ring (ring_of_integers k))
                    (FACT N)))
                (integral_finite_adeles (ring_of_integers k))
          ==> h y = h x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`finite_adele_ring(ring_of_integers(k:A ring))`;
    `finite_adele_topology(ring_of_integers(k:A ring))`;
    `\n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
           (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT n)))
          (integral_finite_adeles (ring_of_integers k))`]
   FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_SB_UNIFORM_GENERIC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT n)`]
                     TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT)
                     THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
      FINITE_ADELE_RING_UNIT_OF_NUM; FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING;
      OPEN_IN_INTEGRAL_FINITE_ADELES; COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; subgroup_of; RING_ADDITIVE_GROUP];
    MESON_TAC[FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_FA_G_MONO];
    ASM_SIMP_TAC[FINITE_ADELE_FACT_MUL_INTEGRAL_NEIGHBOURHOOD]]);;

let RING_SUB_ADD_CANCEL_RULE = RING_RULE
  `ring_sub (r:B ring) (ring_add r a b) a = b`;;

let IN_IMAGE_RING_ADD_MUL = prove
 (`!(r:B ring) s a u y.
     s SUBSET ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r
     ==> (y IN IMAGE (\z. ring_add r a (ring_mul r u z)) s <=>
          y IN ring_carrier r /\ ring_sub r y a IN IMAGE (ring_mul r u) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; GEN_ALL
                 RING_SUB_ADD_CANCEL_RULE] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GEN_ALL
      RING_ADD_SUB_CANCEL_RULE) THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID6 = RING_RULE
 `ring_sub (r:B ring) z b =
  ring_add r (ring_sub r z a) (ring_add r (ring_sub r y b) (ring_neg r
      (ring_sub r y a)))`;;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_COSET_SAME = prove
 (`!(r:B ring) G a b y.
     (!x. x IN G ==> ring_neg r x IN G) /\
     (!x y. x IN G /\ y IN G ==> ring_add r x y IN G) /\
     a IN ring_carrier r /\ b IN ring_carrier r /\ y IN ring_carrier r /\
     ring_sub r y a IN G /\ ring_sub r y b IN G
     ==> !z. z IN ring_carrier r ==> (ring_sub r z a IN G <=> ring_sub r z b
         IN G)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(INST [`r:B ring`,`r:B ring`]
           FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID6);
    MP_TAC(INST [`a:B`,`b:B`; `b:B`,`a:B`]
           FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_RING_ID6)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_VSUM_COSET = prove
 (`!(C:Q->B->bool) (s:Q->bool) (h:B->complex) (j:Q->B) x.
     FINITE s /\
     (!p q. p IN s /\ q IN s /\ C p = C q ==> p = q) /\
     (!p q. p IN s /\ q IN s /\ x IN C p /\ x IN C q ==> C p = C q) /\
     (!q. q IN s /\ x IN C q ==> h x = h (j q)) /\
     (~(?q. q IN s /\ x IN C q) ==> h x = Cx(&0))
     ==> h x = vsum s (\q. h (j q) * (if x IN C q then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?q:Q. q IN s /\ (x:B) IN C q` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q0:Q` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `vsum s (\q:Q. if q = q0 then (h:B->complex)(j q0) else vec 0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[VSUM_DELTA] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
    ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; COMPLEX_MUL_RZERO]]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_SB_COSET_SUM_GENERIC = prove
 (`!(R:B ring) top (G:B->bool) (h:B->complex) (Q:Q->bool) (j:Q->B).
     topological_ring R top /\
     G SUBSET ring_carrier R /\ (!x. x IN G ==> ring_neg R x IN G) /\
     (!x y. x IN G /\ y IN G ==> ring_add R x y IN G) /\ open_in top G /\
     (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\
            ring_sub R y x IN G ==> h y = h x) /\
     compact_in top
      (top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))}) /\
     (!q. q IN Q ==> j q IN ring_carrier R) /\
     (!a. a IN ring_carrier R ==> ?q. q IN Q /\ ring_sub R a (j q) IN G)
     ==> ?s. FINITE s /\ s SUBSET Q /\
             !x. x IN ring_carrier R
                 ==> h x = vsum s (\q. h (j q) *
                       (if x IN {y | y IN ring_carrier R /\ ring_sub R y (j
                           q) IN G}
                        then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = ring_carrier(R:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G})
       Q`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:Q` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\y:B. ring_sub R y ((j:Q->B) q)`; `top:B topology`;
                     `top:B topology`; `G:B->bool`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE]];
    DISCH_THEN(X_CHOOSE_THEN `V:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`;
    `Q:Q->bool`; `V:(B->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:Q->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`;
    `t:Q->bool`] IMAGE_INJECTIVE_IMAGE_OF_SUBSET) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:Q->bool` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  SUBGOAL_THEN `FINITE(s:Q->bool) /\ s SUBSET Q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `s:Q->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`\q. {y | y IN ring_carrier R /\ ring_sub R y ((j:Q->B) q) IN G}`]
   FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_VSUM_COSET)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_COSET_SAME];
    ASM_SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    ONCE_REWRITE_TAC[TAUT `(~p ==> q) <=> (~q ==> p)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:B) IN top closure_of {x | x IN ring_carrier R /\ ~(h x = Cx(&0))}`
    MP_TAC THENL
     [ASM_SMT_TAC[CLOSURE_OF_SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC
     `top closure_of {x:B | x IN ring_carrier R /\ ~(h x = Cx(&0))} SUBSET
      UNIONS (IMAGE (\q. {y | y IN ring_carrier R /\
                              ring_sub R y ((j:Q->B) q) IN G}) t)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM =
  prove
   (`!(k:A ring) (h:finite_adele->complex).
       number_field k /\
       schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
       ==> ?d s c.
            d IN ring_carrier (ring_of_integers k) /\
            ~(d = ring_0 (ring_of_integers k)) /\
            FINITE s /\ s SUBSET ring_carrier k /\
            !x. x IN ring_carrier (finite_adele_ring (ring_of_integers k))
                ==> h x =
                    vsum s (\q. c q *
                      (if x IN
                          IMAGE (\z. ring_add (finite_adele_ring
                              (ring_of_integers k))
                                      (finite_adele_map (ring_of_integers k,k)
                              I q)
                                      (ring_mul (finite_adele_ring
                              (ring_of_integers k))
                                        (finite_adele_map (ring_of_integers
                              k,k) I d) z))
                                (integral_finite_adeles (ring_of_integers k))
                       then Cx(&1) else Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I x IN
              ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      SET_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
                FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_FA_SB_UNIFORM o
      CONJ (ASSUME `number_field (k:A ring)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `integral_finite_adeles (ring_of_integers (k:A ring))`;
      `ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                   (FACT N)`]
                     TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT)
                     THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   FINITE_ADELE_RING_UNIT_OF_NUM;
        FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
        COMPACT_IN_INTEGRAL_FINITE_ADELES;
        RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_num (ring_of_integers k) (FACT N) = ring_of_num k (FACT N) /\
      ring_0 (ring_of_integers k) = ring_0 (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_RING_OF_NUM;
       ring_homomorphism; I_THM];
      ALL_TAC] THEN
    EXISTS_TAC `ring_of_num (ring_of_integers k) (FACT N):A` THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `finite_adele_topology(ring_of_integers(k:A ring))`;
      `IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
               (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT N)))
             (integral_finite_adeles (ring_of_integers k))`;
      `h:finite_adele->complex`; `ring_carrier (k:A ring)`;
      `finite_adele_map (ring_of_integers k,k) (I:A->A)`]
     FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM_AP_SB_COSET_SUM_GENERIC) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
       FINITE_ADELE_FACT_COSET_PRINCIPAL];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `\q.
          (h:finite_adele->complex)
                      (finite_adele_map (ring_of_integers k,k) I q)` THEN
      ASM_SMT_TAC[VSUM_EQ; IN_IMAGE_RING_ADD_MUL; RING_OF_NUM;
        INTEGRAL_FINITE_ADELES_SUBRING; subring_of; RING_OF_NUM_EQ_0;
          number_field; DIVIDES_ZERO; FACT_NZ]]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_LMUL = prove
 (`!m (f:A->complex) a.
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_TRANSLATE = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_INVARIANT_ZERO =
  prove
   (`!G (m:A measure_space) a c (g:A->complex).
       left_invariant_measure G m /\ a IN group_carrier G /\
       (!v. v IN group_carrier G ==> g(group_mul G a v) = c * g v) /\
       ~(c = Cx(&1))
       ==> measure_integral m g = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `g:A->complex`]
      FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!i. (measure_real_integrable m (\x. (g:A->complex)(group_mul G a x)$i)
         <=>
           measure_real_integrable m (\x. (c * g x)$i)) /\
          measure_real_integral m (\x. g(group_mul G a x)$i) =
          measure_real_integral m (\x. (c * g x)$i)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral m (\x. (g:A->complex)(group_mul G a x)) =
      measure_integral m (\x. c * g x)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[measure_integrable; measure_integral]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_LMUL] THEN
    UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_SUPPORT_ZERO = prove
 (`!(k:A ring) m
     (f:finite_adele->complex)
         (h:finite_adele->complex) u w.
     number_field k /\
     haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
         (k:A ring))))
                  (finite_adele_topology (ring_of_integers k)) m /\
     (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
         (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
             (ring_of_integers (k:A ring)))
            ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                x y) = f x * f y) /\
     f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
     u IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\ w
         IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring))) /\
     (!x z. x IN ring_carrier (finite_adele_ring (ring_of_integers
         (k:A ring))) /\ z IN (integral_finite_adeles (ring_of_integers
             (k:A ring)))
            ==> h(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u
                    z) x) = h x) /\
     ~(!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) ==>
         f(ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
             (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u w)
                 z) = Cx(&1))
     ==> measure_integral m (\v. f(ring_neg (finite_adele_ring
         (ring_of_integers (k:A ring))) (ring_mul (finite_adele_ring
             (ring_of_integers (k:A ring))) v w)) * h v) =
         Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:finite_adele` STRIP_ASSUME_TAC)
          THEN
  SUBGOAL_THEN `(z0:finite_adele) IN
      ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
          ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MATCH_MP_TAC FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_INVARIANT_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group (finite_adele_ring (ring_of_integers (k:A ring)))`;
       `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u z0`;
    `f(ring_neg (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
        (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
            (finite_adele_ring (ring_of_integers (k:A ring))) u z0)
                w)):complex`] THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:finite_adele` THEN
       DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
         (finite_adele_ring (ring_of_integers (k:A ring))) (ring_add
             (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                 (finite_adele_ring (ring_of_integers (k:A ring))) u z0) v)
                     w) =
      ring_add (finite_adele_ring (ring_of_integers (k:A ring))) (ring_neg
          (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
              (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                  (finite_adele_ring (ring_of_integers (k:A ring))) u z0) w))
                    (ring_neg (finite_adele_ring (ring_of_integers
                        (k:A ring))) (ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) v w))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (a:B) v w. a IN ring_carrier r /\ v IN ring_carrier r /\
                      w IN ring_carrier r
          ==> ring_neg r (ring_mul r (ring_add r a v) w) =
              ring_add r (ring_neg r (ring_mul r a w))
                         (ring_neg r (ring_mul r v w))`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_NEG; RING_MUL; COMPLEX_MUL_AC];
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(f(ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
         (ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) u w) z0)
             = Cx(&1))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
         (finite_adele_ring (ring_of_integers (k:A ring))) u w) z0 = ring_mul
             (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                 (finite_adele_ring (ring_of_integers (k:A ring))) u z0) w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (u:B) w z. u IN ring_carrier r /\ w IN ring_carrier r /\
                      z IN ring_carrier r
          ==> ring_mul r (ring_mul r u w) z = ring_mul r (ring_mul r u z) w`)
              THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_NEG; RING_MUL; RING_ADD_LNEG; COMPLEX_MUL_LID]]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_OPEN_FINITE_MUL_PREIMAGE = prove
 (`!(r:B ring) top.
     topological_ring r top
     ==> !t. FINITE t
             ==> !v. t SUBSET ring_carrier r /\ open_in top v
                     ==> open_in top {u | u IN ring_carrier r /\
                                          !a. a IN t ==> ring_mul r a u IN
                            v}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[topological_ring]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; SET_RULE `{u:B | u IN s} = s`] THEN
    ASM_SMT_TAC[OPEN_IN_TOPSPACE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier (r:B ring) /\
         !b. b IN a INSERT t ==> ring_mul r b u IN v} =
    {u | u IN topspace (top:B topology) /\ ring_mul r a u IN v} INTER
    {u | u IN ring_carrier r /\ !b. b IN t ==> ring_mul r b u IN v}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_INSERT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]]
      THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `top:B topology` THEN ASM_SIMP_TAC[CONTINUOUS_MAP_RING_MUL;
    CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_COSET_SUM_INVARIANT = prove
 (`!(r:B ring) G (h:B->complex) (j:Q->B) s c u x z.
     G SUBSET ring_carrier r /\
     (!x y. x IN G /\ y IN G ==> ring_add r x y IN G) /\
     (!x. x IN G ==> ring_neg r x IN G) /\
     u IN ring_carrier r /\ (!q. q IN s ==> j q IN ring_carrier r) /\
     (!x. x IN ring_carrier r
          ==> h x = vsum s (\q. c q *
                     (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                      then Cx(&1) else Cx(&0)))) /\
     x IN ring_carrier r /\ z IN G
     ==> h(ring_add r (ring_mul r u z) x) = h x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `G SUBSET ring_carrier (r:B ring)`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_add r (ring_mul r u z) x IN ring_carrier (r:B ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `q:Q` THEN DISCH_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[IN_IMAGE_RING_ADD_MUL; IN_IMAGE] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_add r y (ring_neg r (z:B))` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC
                THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `ring_add r (z:B) y` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC THEN
    ASM_SIMP_TAC[]]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_COSET_SUM_SUPPORT = prove
 (`!(r:B ring) G (h:B->complex) (j:Q->B) s c u x.
     (!x. x IN ring_carrier r
          ==> h x = vsum s (\q. c q *
                     (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                      then Cx(&1) else Cx(&0)))) /\
     x IN ring_carrier r /\
     ~(?q z. q IN s /\ z IN G /\ x = ring_add r (j q) (ring_mul r u z))
     ==> h x = Cx(&0)`,
  ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0; IN_IMAGE; COMPLEX_MUL_RZERO]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_MEASURE_INTEGRAL_EQ_ON = prove
 (`!m (f:A->real^N) g.
     (!x. x IN measure_carrier m ==> f x = g x)
     ==> measure_integral m f = measure_integral m g`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_LOCAL_GENERIC = prove
 (`!(r:B ring) G V (f:B->complex) (h:B->complex) (j:Q->B) s c u
    (m:B measure_space) x y.
     measure_carrier m = ring_carrier r /\
     G SUBSET ring_carrier r /\ V SUBSET ring_carrier r /\
     (!x y. x IN V /\ y IN V ==> ring_add r x y IN V) /\
     (!x. x IN V ==> ring_neg r x IN V) /\
     (!z x. z IN G /\ x IN V ==> ring_mul r z x IN V) /\
     (!x y. x IN ring_carrier r /\ y IN ring_carrier r
            ==> f(ring_add r x y) = f x * f y) /\
     (!x. x IN V ==> f x = Cx(&1)) /\
     u IN ring_carrier r /\ (!q. q IN s ==> j q IN ring_carrier r) /\
     (!x. x IN ring_carrier r
          ==> h x = vsum s (\q. c q *
                     (if x IN IMAGE (\z. ring_add r (j q) (ring_mul r u z)) G
                      then Cx(&1) else Cx(&0)))) /\
     x IN ring_carrier r /\ y IN ring_carrier r /\
     ring_mul r u y IN V /\ (!q. q IN s ==> ring_mul r (j q) y IN V)
     ==> measure_integral m
          (\v. f(ring_neg r (ring_mul r v (ring_add r x y))) * h v) =
         measure_integral m (\v. f(ring_neg r (ring_mul r v x)) * h v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `G SUBSET ring_carrier (r:B ring)`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ASSUME `V SUBSET ring_carrier (r:B ring)`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_MEASURE_INTEGRAL_EQ_ON
    THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(h:B->complex) v = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(ISPECL [`r:B ring`; `G:B->bool`; `h:B->complex`; `j:Q->B`;
                 `s:Q->bool`; `c:Q->complex`; `u:B`; `v:B`]
    FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_COSET_SUM_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:Q` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ring_mul r v y IN (V:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r v y =
      ring_add r (ring_mul r ((j:Q->B) q) y) (ring_mul r z (ring_mul r u y))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      RING_TAC
                  THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (r:B ring) (ring_mul r v (ring_add r x y)) =
    ring_add r (ring_neg r (ring_mul r v x)) (ring_neg r (ring_mul r v y))`
  SUBST1_TAC THENL
   [W(MATCH_MP_TAC o RING_RULE o snd) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_NEG; RING_MUL; COMPLEX_MUL_RID]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_FA_LOCAL = prove
 (`!(k:A ring) m
     (f:finite_adele->complex)
         (h:finite_adele->complex) d s c.
     number_field k /\
     haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
         (k:A ring))))
                  (finite_adele_topology (ring_of_integers k)) m /\
     (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
         (k:A ring))) /\ y IN ring_carrier (finite_adele_ring
             (ring_of_integers (k:A ring)))
            ==> f(ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                x y) = f x * f y) /\
     f(ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) = Cx(&1) /\
     continuous_map (finite_adele_topology (ring_of_integers k),euclidean) f
         /\
     d IN ring_carrier (ring_of_integers k) /\
     FINITE s /\ s SUBSET ring_carrier k /\
     (!x. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
          ==> h x =
              vsum s (\q. c q *
                (if x IN IMAGE (\z. ring_add (finite_adele_ring
                    (ring_of_integers (k:A ring))) ((finite_adele_map
                        (ring_of_integers (k:A ring),k) (I:A->A)) q)
                                     (ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) ((finite_adele_map
                            (ring_of_integers (k:A ring),k) (I:A->A)) d) z))
                            (integral_finite_adeles (ring_of_integers
                            (k:A ring)))
                 then Cx(&1) else Cx(&0))))
     ==> ?U. open_in (finite_adele_topology (ring_of_integers k)) U /\
             ring_0 (finite_adele_ring (ring_of_integers (k:A ring))) IN U /\
             !x y. x IN ring_carrier (finite_adele_ring (ring_of_integers
                 (k:A ring))) /\ y IN U
                   ==> measure_integral m
                        (\v. f(ring_neg (finite_adele_ring (ring_of_integers
                            (k:A ring))) (ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) v (ring_add
                            (finite_adele_ring (ring_of_integers (k:A ring)))
                            x y))) *
                             h v) =
                       measure_integral m
                        (\v. f(ring_neg (finite_adele_ring (ring_of_integers
                            (k:A ring))) (ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) v x)) * h v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ASSUME `s SUBSET ring_carrier (k:A ring)`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
      THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(integral_finite_adeles (ring_of_integers (k:A ring)))
      SUBSET ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`)
          THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
       `finite_adele_topology(ring_of_integers(k:A ring))`;
    `(integral_finite_adeles (ring_of_integers (k:A ring)))`; `ring_of_num
        (finite_adele_ring (ring_of_integers (k:A ring))) (FACT N)`]
            TOPOLOGICAL_RING_UNIT_MUL_IMAGE_OPEN_COMPACT) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
    INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
    COMPACT_IN_INTEGRAL_FINITE_ADELES; FINITE_ADELE_RING_UNIT_OF_NUM; FACT_NZ;
    RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; subgroup_of;
    RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z x. z IN (integral_finite_adeles (ring_of_integers (k:A ring))) /\
          x IN IMAGE (ring_mul (finite_adele_ring (ring_of_integers
              (k:A ring))) (ring_of_num (finite_adele_ring (ring_of_integers
                  (k:A ring))) (FACT N))) (integral_finite_adeles
                      (ring_of_integers (k:A ring)))
          ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) z x
              IN
              IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                  (k:A ring))) (ring_of_num (finite_adele_ring
                      (ring_of_integers (k:A ring))) (FACT N)))
                          (integral_finite_adeles (ring_of_integers
                            (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:finite_adele` THEN
        DISCH_TAC THEN X_GEN_TAC `w:finite_adele` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) z
        w` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (z:B) n w. z IN ring_carrier r /\ n IN ring_carrier r /\
                    w IN ring_carrier r
                    ==> ring_mul r z (ring_mul r n w) =
                        ring_mul r n (ring_mul r z w)`) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP]) THEN
  EXISTS_TAC
   `{y | y IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
       /\
         !a. a IN ((finite_adele_map (ring_of_integers (k:A ring),k)
             (I:A->A)) d) INSERT IMAGE ((finite_adele_map (ring_of_integers
                 (k:A ring),k) (I:A->A))) s
             ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) a
                 y IN
                 IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                     (k:A ring))) (ring_of_num (finite_adele_ring
                         (ring_of_integers (k:A ring))) (FACT N)))
                            (integral_finite_adeles (ring_of_integers
                            (k:A ring)))}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`(finite_adele_ring (ring_of_integers (k:A ring)))`;
         `finite_adele_topology(ring_of_integers(k:A ring))`]
     FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_OPEN_FINITE_MUL_PREIMAGE) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING] THEN
    DISCH_THEN(MP_TAC o SPEC `((finite_adele_map (ring_of_integers
        (k:A ring),k) (I:A->A)) d) INSERT IMAGE ((finite_adele_map
            (ring_of_integers (k:A ring),k) (I:A->A))) s`) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; INSERT_SUBSET; SUBSET;
      FORALL_IN_IMAGE];
    ASM_SMT_TAC[IN_IMAGE; RING_MUL_RZERO];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
         ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d) y IN
        IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
            (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                (FACT N))) (integral_finite_adeles (ring_of_integers
                    (k:A ring))) /\
      !q. q IN s
          ==> ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
              ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) q)
                  y IN
              IMAGE (ring_mul (finite_adele_ring (ring_of_integers
                  (k:A ring))) (ring_of_num (finite_adele_ring
                      (ring_of_integers (k:A ring))) (FACT N)))
                          (integral_finite_adeles (ring_of_integers
                            (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:Q`]
                 FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_LOCAL_GENERIC) THEN
    MAP_EVERY EXISTS_TAC
     [`(integral_finite_adeles (ring_of_integers (k:A ring)))`; `IMAGE
         (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
             (ring_of_num (finite_adele_ring (ring_of_integers (k:A ring)))
                 (FACT N))) (integral_finite_adeles (ring_of_integers
                     (k:A ring)))`;
      `(finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A))`;
          `s:A->bool`; `c:A->complex`; `(finite_adele_map (ring_of_integers
              (k:A ring),k) (I:A->A)) d`] THEN
    ASM_SIMP_TAC[]]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_FA_SUPPORT = prove
 (`!(k:A ring) m psi
     (h:finite_adele->complex) d s c.
     number_field k /\
     haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
         (k:A ring))))
                  (finite_adele_topology (ring_of_integers k)) m /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     psi(ring_0(adele_ring k)) = Cx(&1) /\
     continuous_map (adele_topology k,euclidean) psi /\
     (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     d IN ring_carrier (ring_of_integers k) /\
     ~(d = ring_0 (ring_of_integers k)) /\ s SUBSET ring_carrier k /\
     (!x. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
          ==> h x =
              vsum s (\q. c q *
                (if x IN IMAGE (\z. ring_add (finite_adele_ring
                    (ring_of_integers (k:A ring))) ((finite_adele_map
                        (ring_of_integers (k:A ring),k) (I:A->A)) q)
                                     (ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) ((finite_adele_map
                            (ring_of_integers (k:A ring),k) (I:A->A)) d) z))
                            (integral_finite_adeles (ring_of_integers
                            (k:A ring)))
                 then Cx(&1) else Cx(&0))))
     ==> compact_in (finite_adele_topology (ring_of_integers k))
          (finite_adele_topology (ring_of_integers k) closure_of
           {w | w IN topspace (finite_adele_topology (ring_of_integers k)) /\
                ~(measure_integral m
                   (\v. psi(ring_0(infinite_adele_ring (k:A ring)),ring_neg
                       (finite_adele_ring (ring_of_integers (k:A ring)))
                           (ring_mul (finite_adele_ring (ring_of_integers
                            (k:A ring))) v w)) * h v) =
                  Cx(&0))})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELE_CHARACTER_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_CHARACTER_DUAL_COMPACT_OPEN) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ASSUME `s SUBSET ring_carrier (k:A ring)`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
      THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(integral_finite_adeles (ring_of_integers (k:A ring)))
      SUBSET ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`)
          THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring (ring_of_integers (k:A ring)))
      ((finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A)) d)`
          ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
      ring_of_integers; SUBRING_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `topspace (finite_adele_topology (ring_of_integers (k:A ring))) =
    ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN ring_carrier (finite_adele_ring (ring_of_integers (k:A ring)))
       /\ z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
          ==> (h:finite_adele->complex)
              (ring_add (finite_adele_ring (ring_of_integers (k:A ring)))
                  (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
                      ((finite_adele_map (ring_of_integers (k:A ring),k)
                          (I:A->A)) d) z) x) =
              h x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:Q`]
      FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_COSET_SUM_INVARIANT) THEN
    MAP_EVERY EXISTS_TAC [`(integral_finite_adeles (ring_of_integers
        (k:A ring)))`; `(finite_adele_map (ring_of_integers (k:A ring),k)
            (I:A->A))`; `s:A->bool`; `c:A->complex`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (finite_adele_topology (ring_of_integers
      (k:A ring))) (IMAGE (ring_mul (finite_adele_ring (ring_of_integers
          (k:A ring))) (ring_inv (finite_adele_ring (ring_of_integers
              (k:A ring))) ((finite_adele_map (ring_of_integers (k:A ring),k)
                  (I:A->A)) d))) {w | w IN ring_carrier (finite_adele_ring
                      (ring_of_integers (k:A ring))) /\ !z. z IN
                          (integral_finite_adeles (ring_of_integers
                            (k:A ring))) ==> psi(ring_0(infinite_adele_ring
                            (k:A ring)),ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) w z) = Cx(&1)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
        ASM_SMT_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP;
          TOPOLOGICAL_RING_UNIT_MUL_HOMEOMORPHIC_MAP;
          TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_UNIT_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `IMAGE (ring_mul (finite_adele_ring (ring_of_integers
      (k:A ring))) (ring_inv (finite_adele_ring (ring_of_integers
          (k:A ring))) ((finite_adele_map (ring_of_integers (k:A ring),k)
              (I:A->A)) d))) {w | w IN ring_carrier (finite_adele_ring
                  (ring_of_integers (k:A ring))) /\ !z. z IN
                      (integral_finite_adeles (ring_of_integers (k:A ring)))
                          ==> psi(ring_0(infinite_adele_ring
                            (k:A ring)),ring_mul (finite_adele_ring
                            (ring_of_integers (k:A ring))) w z) = Cx(&1)}`
                            THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `w:finite_adele` THEN
      STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
        ==> psi(ring_0(infinite_adele_ring (k:A ring)),ring_mul
            (finite_adele_ring (ring_of_integers (k:A ring))) (ring_mul
                (finite_adele_ring (ring_of_integers (k:A ring)))
                    ((finite_adele_map (ring_of_integers (k:A ring),k)
                        (I:A->A)) d) w) z) = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:finite_adele measure_space`;
                   `\a. (psi:adele->complex)(ring_0
                           (infinite_adele_ring (k:A ring)),a)`;
                            `h:finite_adele->complex`;
                   `(finite_adele_map (ring_of_integers (k:A ring),k)
                       (I:A->A)) d`; `w:finite_adele`]
                      FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_SUPPORT_ZERO)
                              THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_IMAGE; RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID;
    RING_MUL]);;

let FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT =
  prove
   (`!(k:A ring) m psi
       (h:finite_adele->complex).
       number_field k /\
       haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
           (k:A ring))))
                    (finite_adele_topology (ring_of_integers k)) m /\
       adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       schwartz_bruhat (finite_adele_topology (ring_of_integers k)) h
       ==> schwartz_bruhat (finite_adele_topology (ring_of_integers k))
            (\w. measure_integral m
                  (\v. psi(ring_0(infinite_adele_ring (k:A ring)),ring_neg
                      (finite_adele_ring (ring_of_integers (k:A ring)))
                          (ring_mul (finite_adele_ring (ring_of_integers
                              (k:A ring))) v w)) * h v))`,
    REWRITE_TAC[adelic_additive_character] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `s:A->bool`
      (X_CHOOSE_THEN `c:A->complex` STRIP_ASSUME_TAC))) THEN
    REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:complex->bool` THEN
      MP_TAC(ISPECL [`k:A ring`; `m:finite_adele measure_space`;
                     `\a. (psi:adele->complex)(ring_0
                             (infinite_adele_ring (k:A ring)),a)`;
                              `h:finite_adele->complex`;
                     `d:A`; `s:A->bool`; `c:A->complex`]
                       FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_FA_LOCAL) THEN
      ASM_SMT_TAC[OPEN_IN_SUBSET; TOPOLOGICAL_RING_OPEN_IN_ADD_STABLE;
        TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_ADD;
          ADELE_CHARACTER_FINITE_PART; topological_ring;
            RING_OF_INTEGERS_FRACTION_FIELD];
      MP_TAC(SPEC_ALL FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT_AP_SB_FA_SUPPORT)
        THEN
      ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of the indicator of a principal coset of the        *)
(* integral finite adeles.                                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_FOURIER_INDICATOR_PRINCIPAL_COSET =
  prove
   (`!(k:A ring) m psi a d w.
         number_field k /\
         haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers
             k)))
                      (finite_adele_topology(ring_of_integers k)) m /\
         (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
                y IN ring_carrier(finite_adele_ring(ring_of_integers k))
                ==> psi(ring_add (finite_adele_ring(ring_of_integers k)) x y) =
                    psi x * psi y) /\
         a IN ring_carrier k /\ d IN ring_carrier k /\
         w IN ring_carrier(finite_adele_ring(ring_of_integers k))
         ==> measure_integral m
              (\v. psi(ring_neg (finite_adele_ring(ring_of_integers k))
                        (ring_mul (finite_adele_ring(ring_of_integers k)) v w))
                            *
                   (if v IN IMAGE (\z. ring_add
                             (finite_adele_ring(ring_of_integers k))
                             (finite_adele_map (ring_of_integers k,k) I a)
                             (ring_mul (finite_adele_ring(ring_of_integers k))
                                (finite_adele_map (ring_of_integers k,k) I d)
                              z))
                            (integral_finite_adeles(ring_of_integers k))
                    then Cx(&1) else Cx(&0))) =
             psi(ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k))
                      (finite_adele_map (ring_of_integers k,k) I a) w)) *
             Cx(measure_value m
                 (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I a)
                              (ring_mul (finite_adele_ring(ring_of_integers k))
                                 (finite_adele_map (ring_of_integers k,k) I d)
                              z))
                        (integral_finite_adeles(ring_of_integers k)))) *
             (if !z. z IN integral_finite_adeles(ring_of_integers k)
                     ==> psi(ring_mul (finite_adele_ring(ring_of_integers k))
                              (ring_mul (finite_adele_ring(ring_of_integers k))
                                 (finite_adele_map (ring_of_integers k,k) I d)
                              w)
                              z) = Cx(&1)
              then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY;
        RING_OF_INTEGERS_FRACTION_FIELD]);;

(* A neighbourhood of 0 in the finite adeles contains the image of a        *)
(* nonzero principal ideal: a common nonzero element of finitely many        *)
(* nonzero ideals, membership in a power of the ideal of a completion, and   *)
(* the multiple itself.                                                      *)
let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_COMMON_ELT = prove
 (`!(r:A ring) S.
     integral_domain r /\ FINITE S /\
     (!P. P IN S ==> ring_ideal r P /\ ~(P = {ring_0 r}))
     ==> ?c. c IN ring_carrier r /\ ~(c = ring_0 r) /\
             !P. P IN S ==> c IN P`,
  MATCH_ACCEPT_TAC FINITE_ADELE_LOCALLY_CONSTANT_COSET_SUM_LCS_COMMON_NONZERO);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_ACM_POW = prove
 (`!(r:A ring) j n a.
        noetherian_ring r /\ ring_ideal r j /\ a IN ring_carrier r
        ==> (adic_completion_ring_map r j a IN
             ideal_pow (adic_completion_ring r j)
              (ideal_generated (adic_completion_ring r j)
                (IMAGE (adic_completion_ring_map r j) j)) n <=>
             a IN ideal_pow r j n)`,
  MATCH_ACCEPT_TAC
   FINITE_ADELE_LOCALLY_CONSTANT_COSET_SUM_LCS_ADIC_MAP_IN_POW);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_OPEN_MULT =
  prove
 (`!(r:A ring) (k:B ring) h
    (U:finite_adele->bool).
     dedekind_domain r /\ field_of_fractions (r,k) h /\
     open_in (finite_adele_topology r) U /\
     ring_0 (finite_adele_ring r) IN U
     ==> ?d. d IN ring_carrier r /\ ~(d = ring_0 r) /\
             !a. a IN ideal_generated r {d}
                 ==> finite_adele_map (r,k) h (h a) IN U`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `open_in (finite_adele_topology r) (U:finite_adele->bool)` THEN
  ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0(finite_adele_ring (r:A ring))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
   `v:(A->bool)->adic_number->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `S = {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
          ~((v:(A->bool)->adic_number->bool) P =
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier (adic_completion_ring r P)))}` THEN
  SUBGOAL_THEN `FINITE(S:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. ?n. prime_ideal r P /\ ~(P = {ring_0 r})
            ==> !N z.
                 n <= N /\
                 z IN ring_carrier
                       (fraction_ring(adic_completion_ring (r:A ring) P)) /\
                 ring_sub (fraction_ring(adic_completion_ring r P))
                  (ring_0(finite_adele_ring r) P) z IN
                 IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_pow (adic_completion_ring r P)
                         (ideal_generated (adic_completion_ring r P)
                           (IMAGE (adic_completion_ring_map r P) P)) N)
                 ==> z IN
                     (v:(A->bool)->adic_number
                        ->bool) P`
  MP_TAC THENL
   [ASM_SMT_TAC[ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD;
     IN_CARTESIAN_PRODUCT];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:(A->bool)->num` (LABEL_TAC "n"))] THEN
  MP_TAC(ISPEC `IMAGE (n:(A->bool)->num) S` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_COMMON_ELT)
    THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN EXPAND_TAC "S" THEN
    SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `ring_pow r c N:A` THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ !P. P IN S ==> a IN ideal_pow r P N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC `(a:A) IN ideal_generated r {ring_pow r c N}` THEN
      SPEC_TAC(`a:A`,`a:A`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET] THEN
      MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(P:A->bool) IN S` THEN EXPAND_TAC "S" THEN
      SIMP_TAC[IN_ELIM_THM; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[finite_adele_map; REWRITE_RULE[IN]
     RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (a:A) IN
    ring_carrier(adic_completion_ring r P)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(v:(A->bool)->adic_number->bool) P =
    IMAGE (ring_fractionate (adic_completion_ring r P)
            {a | ring_regular (adic_completion_ring r P) a})
          (ring_carrier (adic_completion_ring r P))` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:A->bool) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REMOVE_THEN "n" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`N:num`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r P) a}
      (adic_completion_ring_map r P (a:A))`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `{a | ring_regular (adic_completion_ring (r:A ring) P) a}`]
   RING_HOMOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_0]) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_ACM_POW;
                 DEDEKIND_IMP_NOETHERIAN; PRIME_IMP_RING_IDEAL]]);;
