(* ========================================================================= *)
(* Stone-Weierstrass for the algebra spanned by evaluations of spectral      *)
(* points. A real function on a family of points is approximable             *)
(* (rh_tensor_rate_log_approx_approximable) when it is uniformly close to    *)
(* log v(x) - log v(y) for nonzero objects x, y; approximable functions are  *)
(* closed under addition and negation (RH_TENSOR_RATE_LOG_APPROX_ADD, _NEG)  *)
(* and contain the multiples of evaluations                                  *)
(* (RH_TENSOR_RATE_LOG_APPROX_BASIC), hence all continuous functions on a    *)
(* compact injective family (RH_TENSOR_RATE_LOG_APPROX_ALL); consequence:    *)
(* closed sets of points are detected by two-object comparisons              *)
(* (RH_TENSOR_RATE_LOG_APPROX_DETECT).                                       *)
(*                                                                           *)
(*   rh_tensor_rate_log_approx_approximable k s D v f                        *)
(*       f is approximable on D for the family v of points over s            *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_compactness.ml).                          *)
(* - A family of points is v:B->(S)layout#(idx->A)->real on a domain set     *)
(*   D:B->bool, with values that are points on D (a hypothesis of the        *)
(*   lemmas); the bounds are for all a IN D. In                              *)
(*   RH_TENSOR_RATE_LOG_APPROX_ALL the domain is the topspace of a compact   *)
(*   topology top on B, v is a continuous_map into the point topology and    *)
(*   is injective on topspace top.                                           *)
(* - The logarithm is lib_rlog (log 0 = 0); f + g and -f are pointwise on D. *)
(* - RH_TENSOR_RATE_LOG_APPROX_DETECT: the closed set is c with closed_in on *)
(*   the point topology, the point is ph IN topspace of the point topology.  *)
(* - RH_TENSOR_RATE_STONE_WEIERSTRASS is the Stone-Weierstrass theorem on a  *)
(*   compact topological space (adapted from STONE_WEIERSTRASS_ALT of        *)
(*   Multivariate/realanalysis.ml); the algebra is the span of the           *)
(*   evaluations (RH_TENSOR_RATE_SPAN_ADD, _SPAN_MUL).                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_compactness.ml";;
needs "Tensor/rh_tensor_rate_basic.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_tensor_rate_log_approx_approximable = new_definition
 `rh_tensor_rate_log_approx_approximable (k:A ring) (s:S->bool) (D:B->bool)
      (v:B->(S)layout#(idx->A)->real) (f:B->real) <=>
    !e. &0 < e
        ==> ?x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
                  ~(x = tr_schanuel_tensor_price_obj_zero k) /\
                  ~(y = tr_schanuel_tensor_price_obj_zero k) /\
                  !a. a IN D
                      ==> abs(lib_rlog (v a x) - lib_rlog (v a y) -
                              f a) <= e`;;

let RH_TENSOR_RATE_OBJS_MUL_NZ = prove
 (`!(k:A ring) (s:S->bool) x y.
        field k /\ x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_obj_mul k x y IN rh_tensor_rate_objs k s /\
            ~(tr_schanuel_tensor_price_obj_mul k x y = tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; RH_TENSOR_RATE_OBJS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO]);;

let RH_TENSOR_RATE_OBJS_POW_NZ = prove
 (`!(k:A ring) (s:S->bool) x n.
        field k /\ x IN rh_tensor_rate_objs k s /\ ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_obj_pow k x n IN rh_tensor_rate_objs k s /\
            ~(tr_schanuel_tensor_price_obj_pow k x n = tr_schanuel_tensor_price_obj_zero k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO];
    ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
      RH_TENSOR_RATE_OBJS_MUL_NZ]]);;

let RH_TENSOR_RATE_LOG_APPROX_ADD = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v f g.
        field k /\ (!a. a IN D ==> rh_tensor_rate_is_point k s (v a)) /\
        rh_tensor_rate_log_approx_approximable k s D v f /\
        rh_tensor_rate_log_approx_approximable k s D v g
        ==> rh_tensor_rate_log_approx_approximable k s D v (\a. f a + g a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_log_approx_approximable] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(S)layout#(idx->A)`
    (X_CHOOSE_THEN `y:(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x':(S)layout#(idx->A)`
    (X_CHOOSE_THEN `y':(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`tr_schanuel_tensor_price_obj_mul k (x:(S)layout#(idx->A)) x'`;
                        `tr_schanuel_tensor_price_obj_mul k (y:(S)layout#(idx->A)) y'`] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_MUL_NZ] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_tensor_rate_is_point (k:A ring) (s:S->bool) (v (a:B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_POINT_MUL] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_POS; LIB_RLOG_MUL]);;

let RH_TENSOR_RATE_LOG_APPROX_NEG = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v f.
        rh_tensor_rate_log_approx_approximable k s D v f
        ==> rh_tensor_rate_log_approx_approximable k s D v (\a. --(f a))`,
  ASM_SMT_TAC[rh_tensor_rate_log_approx_approximable]);;

let RH_TENSOR_RATE_LOG_ERROR = prove
 (`!B c e. &0 <= c /\ &0 < e
           ==> ?n m. 0 < n /\
                     !t. &0 <= t /\ t <= B
                         ==> abs((&m * log(&n + t) - &m * log(&n)) - c * t) <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `max (&1) ((B * (&1 + c * B)) / e)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(SPEC `c * &n` FLOOR_POS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  MP_TAC(SPEC `c * &n` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `m:num`] THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n + t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L = log(&n + t) - log(&n)` THEN
  SUBGOAL_THEN `&0 <= L` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_SUB_LE; LOG_MONO_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&n * L <= t` ASSUME_TAC THENL
   [MP_TAC(SPEC `t / &n` LOG_LE_STRONG) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 + t / &n = (&n + t) / &n` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &n` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_DIV; REAL_LE_RDIV_EQ] THEN EXPAND_TAC "L" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t <= (&n + t) * L` ASSUME_TAC THENL
   [MP_TAC(SPEC `--(t / (&n + t))` LOG_LE_STRONG) THEN
    SUBGOAL_THEN `&1 + --(t / (&n + t)) = &n / (&n + t)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &n + t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LT_DIV; LOG_DIV; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&m * log(&n + t) - &m * log(&n) = &m * L` SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_BOUNDS] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(&n + t) * (c * t - &m * L) <= (&n + t) * e` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `c * t <= c * B /\ &0 <= c * B` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_MUL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&m * t <= &m * ((&n + t) * L) /\
      t * (c * (&n + t) - &m) <= t * (&1 + c * B) /\
      t * (&1 + c * B) <= B * (&1 + c * B) /\
      B * (&1 + c * B) <= &n * e /\
      &n * e <= (&n + t) * e
      ==> (&n + t) * (c * t - &m * L) <= (&n + t) * e`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_LDIV_EQ];
    MATCH_MP_TAC(REAL_ARITH
     `&m * L <= (c * &n) * L /\ c * (&n * L) <= c * t /\ &0 < e
      ==> &m * L - c * t <= e`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_LMUL]]);;

let RH_TENSOR_RATE_LOG_APPROX_BASIC_NN = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v x c.
        field k /\ FINITE s /\ ~(s = {}) /\
        (!a. a IN D ==> rh_tensor_rate_is_point k s (v a)) /\
        x IN rh_tensor_rate_objs k s /\ &0 <= c
        ==> rh_tensor_rate_log_approx_approximable k s D v (\a. c * v a x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_log_approx_approximable] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&(rh_tensor_rate_tensor_rank (k:A ring) (s:S->bool) x)`; `c:real`; `e:real`]
    RH_TENSOR_RATE_LOG_ERROR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `y = tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label (k:A ring) (s:S->bool) (\a. a)
                       (ixnums n))` THEN
  SUBGOAL_THEN `(y:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s /\
                ~(y = tr_schanuel_tensor_price_obj_zero k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_LABEL_IN_OBJS; TR_BASIC_FINITE_IXNUMS;
      TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_BASIC_IN_IXNUMS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) y`;
                 `rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) x`]
    RH_TENSOR_RATE_TENSOR_CLASS_ADD_IN) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RH_TENSOR_RATE_TENSOR_CLASS_ONTO) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING) THEN
  ASM_REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((z:(S)layout#(idx->A)) = tr_schanuel_tensor_price_obj_zero (k:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN `rh_tensor_rate_tensor_class_le (k:A ring) (s:S->bool)
                    (rh_tensor_rate_tensor_class k s y) (rh_tensor_rate_tensor_class k s z)`
    MP_TAC THENL
     [
      ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_ADD_LE_ADD; RH_TENSOR_RATE_TENSOR_CLASS_IN;
        RH_TENSOR_RATE_TENSOR_CLASS_NONNEG];
      ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE;
        RH_TENSOR_RATE_OBJS_OBJ]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`tr_schanuel_tensor_price_obj_pow k (z:(S)layout#(idx->A)) m`;
                        `tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) m`] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_POW_NZ] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_tensor_rate_is_point (k:A ring) (s:S->bool) (v (a:B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_POINT_POW; LIB_RLOG_POW] THEN
  SUBGOAL_THEN `(v:B->(S)layout#(idx->A)->real) a y = &n` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_POINT_DIAG; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_POINT_VALUE_SPEC; rh_tensor_rate_semiring_hom;
    RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_POINT_NONNEG; RH_TENSOR_RATE_POINT_LE_RANK;
    LIB_RLOG_POS]);;

let RH_TENSOR_RATE_LOG_APPROX_BASIC = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v x c.
        field k /\ FINITE s /\ ~(s = {}) /\
        (!a. a IN D ==> rh_tensor_rate_is_point k s (v a)) /\
        x IN rh_tensor_rate_objs k s
        ==> rh_tensor_rate_log_approx_approximable k s D v (\a. c * v a x)`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `&0 <= c \/ &0 <= --c`) THENL
   [MATCH_MP_TAC RH_TENSOR_RATE_LOG_APPROX_BASIC_NN THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `D:B->bool`; `v:B->(S)layout#(idx->A)->real`;
                   `x:(S)layout#(idx->A)`; `--c:real`] RH_TENSOR_RATE_LOG_APPROX_BASIC_NN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_TENSOR_RATE_LOG_APPROX_NEG) THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_NEG_NEG]]);;

let RH_TENSOR_RATE_LOG_APPROX_ZERO = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v.
        field k /\ FINITE s /\ ~(s = {}) /\
        (!a. a IN D ==> rh_tensor_rate_is_point k s (v a))
        ==> rh_tensor_rate_log_approx_approximable k s D v (\a. &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `D:B->bool`; `v:B->(S)layout#(idx->A)->real`;
                 `tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)`; `&0`]
    RH_TENSOR_RATE_LOG_APPROX_BASIC) THEN
  ASM_REWRITE_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; REAL_MUL_LZERO]);;

let RH_TENSOR_RATE_STONE_WEIERSTRASS = prove
 (`!(top:B topology) (P:(B->real)->bool).
        compact_space top /\
        (!f. P f ==> continuous_map (top,euclideanreal) f) /\
        (!c. P(\x. c)) /\
        (!f g. P(f) /\ P(g) ==> P(\x. f x + g x)) /\
        (!f g. P(f) /\ P(g) ==> P(\x. f x * g x)) /\
        (!x y. x IN topspace top /\ y IN topspace top /\ ~(x = y)
               ==> ?f. P(f) /\ ~(f x = f y))
        ==> !f e. continuous_map (top,euclideanreal) f /\ &0 < e
                  ==> ?g. P(g) /\ !x. x IN topspace top ==> abs(f x - g x) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY ABBREV_TAC
   [`C = \f:B->real. continuous_map (top,euclideanreal) f`;
    `A = \f. C f /\
             !e. &0 < e
               ==> ?g. P(g) /\ !x:B. x IN topspace top ==> abs(f x - g x) < e`] THEN
  SUBGOAL_THEN `!f:B->real. C(f) ==> A(f)` MP_TAC THENL
   [ALL_TAC; MAP_EVERY EXPAND_TAC ["A"; "C"] THEN SIMP_TAC[]] THEN
  SUBGOAL_THEN `!c:real. A(\x:B. c)` (LABEL_TAC "const") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!f g:B->real. A(f) /\ A(g) ==> A(\x. f x + g x)`
  (LABEL_TAC "add") THENL
   [MAP_EVERY EXPAND_TAC ["A"; "C"] THEN SIMP_TAC[CONTINUOUS_MAP_REAL_ADD] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MP_TAC th) THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `e / &2` o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[REAL_HALF; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `g':B->real` THEN STRIP_TAC THEN
    X_GEN_TAC `f':B->real` THEN STRIP_TAC THEN
    EXISTS_TAC `(\x. f' x + g' x):B->real` THEN
    ASM_SIMP_TAC[REAL_ARITH
     `abs(f - f') < e / &2 /\ abs(g - g') < e / &2
      ==> abs((f + g) - (f' + g')) < e`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->real. A(f) ==> C(f)` (LABEL_TAC "AC") THENL
   [EXPAND_TAC "A" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->real. C(f) ==> real_bounded(IMAGE f (topspace top))`
  (LABEL_TAC "bound") THENL
   [ASM_SMT_TAC[IMAGE_COMPACT_IN; compact_space; COMPACT_IN_EUCLIDEANREAL;
     MBOUNDED_REAL_EUCLIDEAN_METRIC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c (f:B->real). A(f) ==> A(\x. c * f x)`
  (LABEL_TAC "mul") THENL
   [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["A"; "C"] THEN
    SIMP_TAC[CONTINUOUS_MAP_REAL_LMUL] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      MP_TAC(SPEC `e / (abs c + &1)` (CONJUNCT2 th))) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < abs c + &1`] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x:B. c * (g:B->real) x` THEN
    ASM_SIMP_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
    ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN topspace top /\ y IN topspace top /\ ~(x = y)
          ==> ?f:B->real. A(f) /\ ~(f x = f y)`
  (LABEL_TAC "sep") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!f. A(f) ==> A(\x:B. abs(f x))` (LABEL_TAC "abs") THENL
   [SUBGOAL_THEN
     `!p. polynomial_function p ==> !f:B->real. P f ==> P(\x. p(f x))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC POLYNOMIAL_FUNCTION_INDUCT THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `f:B->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `real_bounded(IMAGE (f:B->real) (topspace top))` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b"))) THEN
    UNDISCH_TAC `(A:(B->real)->bool) f` THEN MAP_EVERY EXPAND_TAC ["A"; "C"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_ABS] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:real. abs x`; `real_interval[--(b + &1),b + &1]`;
                   `e / &2`] REAL_STONE_WEIERSTRASS_POLYNOMIAL_FUNCTION) THEN
    ASM_SIMP_TAC[REAL_COMPACT_INTERVAL; REAL_CONTINUOUS_ON_ABS; REAL_HALF;
                 REAL_CONTINUOUS_ON_ID; IN_REAL_INTERVAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:real->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p"))) THEN
    REMOVE_THEN "f" (MP_TAC o SPEC `min (e / &2) (&1)`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_LT_MIN]] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g"))) THEN
    EXISTS_TAC `\x:B. (p:real->real) (g x)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->real g. A(f) /\ A(g) ==> A(\x. max (f x) (g x))`
  (LABEL_TAC "max") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ARITH
     `max a b = inv(&2) * (a + b + abs(a + -- &1 * b))`] THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:B->real g. A(f) /\ A(g) ==> A(\x. min (f x) (g x))`
  (LABEL_TAC "min") THENL
   [ASM_SIMP_TAC[REAL_ARITH `min a b = -- &1 * (max(-- &1 * a) (-- &1 * b))`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ (!f. f IN t ==> A(f)) ==> A(\x:B. sup {f(x) | f IN t})`
  (LABEL_TAC "sup") THENL
   [REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[FORALL_IN_INSERT; SIMPLE_IMAGE; IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_IMAGE;
      IMAGE_EQ_EMPTY] THEN
    ASM_SMT_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ (!f. f IN t ==> A(f)) ==> A(\x:B. inf {f(x) | f IN t})`
  (LABEL_TAC "inf") THENL
   [REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[FORALL_IN_INSERT; SIMPLE_IMAGE; IMAGE_CLAUSES; INF_INSERT_FINITE; FINITE_IMAGE;
      IMAGE_EQ_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`f:B->real`; `t:(B->real)->bool`] THEN
    ASM_CASES_TAC `t:(B->real)->bool = {}` THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->real e.
      C(f) /\ &0 < e ==> ?g. A(g) /\ !x. x IN topspace top ==> abs(f x - g x) < e`
  ASSUME_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `f:B->real` THEN DISCH_TAC THEN EXPAND_TAC "A" THEN
    CONJ_TAC THENL [FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->real`; `e / &2`]) THEN
    ASM_REWRITE_TAC[REAL_HALF; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `h:B->real` THEN EXPAND_TAC "A" THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2` o CONJUNCT2) THEN
    ASM_SMT_TAC[]] THEN
  REPEAT GEN_TAC THEN EXPAND_TAC "C" THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN topspace top /\ y IN topspace top
          ==> ?h:B->real. A(h) /\ h(x) = f(x) /\ h(y) = f(y)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `y:B = x` THENL
     [EXISTS_TAC `\z:B. (f:B->real) x` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `?h:B->real. A(h) /\ ~(h x = h y)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\z. (f y - f x) / (h y - h x) * (h:B->real)(z) +
                      (f x - (f y - f x) / (h y - h x) * h(x))` THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `~((h:B->real) x = h y)` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f2:B->B->B->real` THEN DISCH_TAC THEN
  ABBREV_TAC `G = \x y.
    {z | z IN topspace top /\ (f2:B->B->B->real) x y z < f(z) + e}` THEN
  SUBGOAL_THEN `!x y:B. x IN topspace top /\ y IN topspace top
                        ==> x IN G x y /\ y IN G x y`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_ADDR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN topspace top ==> ?f1. A(f1) /\ f1 x = f x /\
                        !y:B. y IN topspace top ==> f1 y < f y + e`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [COMPACT_SPACE_ALT]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `{(G:B->B->B->bool) x y | y IN topspace top}`) THEN
    REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; FORALL_IN_IMAGE; ETA_AX] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      EXPAND_TAC "G" THEN X_GEN_TAC `w:B` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`\z:B. (f2:B->B->B->real) x w z - f z`; `top:B topology`;
                     `euclideanreal`; `{t:real | t < e}`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM;
        REAL_ARITH `x - y < e <=> x < y + e`] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
      ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE; UNIONS_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\z:B. inf {f2 (x:B) (y:B) z | y IN t}` THEN
    REPEAT CONJ_TAC THENL
     [REMOVE_THEN "inf" (MP_TAC o SPEC
       `IMAGE (\y z. (f2:B->B->B->real) x y z) t`) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; SIMPLE_IMAGE; ETA_AX] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM IMAGE_o; o_DEF];
      GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `x = min x x`] THEN
      REWRITE_TAC[REAL_MIN_INF; INSERT_AC] THEN AP_TERM_TAC THEN ASM SET_TAC[];
      SUBGOAL_THEN `~(t:B->bool = {})` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_INF_LT_FINITE; SIMPLE_IMAGE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
        EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `topspace top SUBSET {y:B | ?z:B. z IN t /\ y IN G (x:B) z}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
      EXPAND_TAC "G" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `f1:B->B->real` THEN DISCH_TAC] THEN
  ABBREV_TAC `H = \x:B. {z:B | z IN topspace top /\ f z - e < f1 x z}` THEN
  SUBGOAL_THEN `!x:B. x IN topspace top ==> x IN (H x)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COMPACT_SPACE_ALT]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{(H:B->B->bool) x | x IN topspace top}`) THEN
  REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    EXPAND_TAC "H" THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\z:B. f z - (f1:B->B->real) x z`; `top:B topology`;
                   `euclideanreal`; `{t:real | t < e}`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM;
      REAL_ARITH `x - y < z <=> x - z < y`] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    ASM_REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE; UNIONS_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\z:B. sup {f1 (x:B) z | x IN t}` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "sup" (MP_TAC o SPEC `IMAGE (f1:B->B->real) t`) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; SIMPLE_IMAGE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(t:B->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SIMPLE_IMAGE; REAL_ARITH `abs(f - s) < e <=> f - e < s /\ s < f + e`;
    REAL_SUP_LT_FINITE; REAL_LT_SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; EXISTS_IN_IMAGE;
    FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  UNDISCH_TAC `topspace top SUBSET {y:B | ?x:B. x IN t /\ y IN H x}` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  EXPAND_TAC "H" THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let RH_TENSOR_RATE_SPAN_MUL = prove
 (`!(D:B->bool) (O:C->bool) (ev:B->C->real) (mul:C->C->C) S1 c1 S2 c2.
        FINITE S1 /\ S1 SUBSET O /\ FINITE S2 /\ S2 SUBSET O /\
        (!x y. x IN O /\ y IN O ==> mul x y IN O) /\
        (!a x y. a IN D /\ x IN O /\ y IN O ==> ev a (mul x y) = ev a x * ev a y)
        ==> ?S c. FINITE S /\ S SUBSET O /\
                  !a. a IN D
                      ==> sum S1 (\x. c1 x * ev a x) * sum S2 (\y. c2 y * ev a y) =
                          sum S (\z. c z * ev a z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = {(x:C),(y:C) | x IN S1 /\ y IN S2}` THEN
  SUBGOAL_THEN `FINITE (P:C#C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_PRODUCT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\p:C#C. (mul:C->C->C) (FST p) (SND p)) P` THEN
  EXISTS_TAC `\z. sum {p | p IN P /\ (mul:C->C->C) (FST p) (SND p) = z}
                      (\p:C#C. (c1:C->real) (FST p) * (c2:C->real) (SND p))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "P" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_RMUL] THEN
  SUBGOAL_THEN
   `sum S1 (\x. sum S2 (\y. ((c1:C->real) x * (ev:B->C->real) a x) * (c2 y * ev a y))) =
    sum P (\p:C#C. c1 (FST p) * c2 (SND p) * ev a ((mul:C->C->C) (FST p) (SND p)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_SUM_PRODUCT]THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
     [`\p:C#C. (mul:C->C->C) (FST p) (SND p)`] SUM_IMAGE_GEN) o lhand o snd) THEN
  ASM_SMT_TAC[SUM_EQ]);;

let RH_TENSOR_RATE_SPAN_ADD = prove
 (`!(D:B->bool) (O:C->bool) (ev:B->C->real) S1 c1 S2 c2.
        FINITE S1 /\ S1 SUBSET O /\ FINITE S2 /\ S2 SUBSET O
        ==> ?S c. FINITE S /\ S SUBSET O /\
                  !a. a IN D
                      ==> sum S1 (\x. c1 x * ev a x) + sum S2 (\y. c2 y * ev a y) =
                          sum S (\z. c z * ev a z)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(S1:C->bool) UNION S2` THEN
  EXISTS_TAC `\z:C. (if z IN S1 then (c1:C->real) z else &0) +
                    (if z IN S2 then (c2:C->real) z else &0)` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_ADD_RDISTRIB; SUM_ADD; FINITE_UNION] THEN
  BINOP_TAC THEN CONV_TAC SYM_CONV THENL
   [TRANS_TAC EQ_TRANS
     `sum S1 (\z:C. (if z IN S1 then (c1:C->real) z else &0) * (ev:B->C->real) a z)`;
    TRANS_TAC EQ_TRANS
     `sum S2 (\z:C. (if z IN S2 then (c2:C->real) z else &0) * (ev:B->C->real) a z)`] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[SUM_SUPERSET];
     MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[]]));;

let RH_TENSOR_RATE_LOG_APPROX_SUM = prove
 (`!(k:A ring) (s:S->bool) (D:B->bool) v c S.
        field k /\ FINITE s /\ ~(s = {}) /\
        (!a. a IN D ==> rh_tensor_rate_is_point k s (v a)) /\
        FINITE S /\ S SUBSET rh_tensor_rate_objs k s
        ==> rh_tensor_rate_log_approx_approximable k s D v
              (\a. sum S (\z. c z * v a z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`S:((S)layout#(idx->A))->bool`,`S:((S)layout#(idx->A))->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SUM_CLAUSES; INSERT_SUBSET; RH_TENSOR_RATE_LOG_APPROX_ZERO;
    RH_TENSOR_RATE_LOG_APPROX_ADD; RH_TENSOR_RATE_LOG_APPROX_BASIC]);;

let RH_TENSOR_RATE_LOG_APPROX_ALL = prove
 (`!(k:A ring) (s:S->bool) (top:B topology) v f.
        field k /\ FINITE s /\ ~(s = {}) /\ compact_space top /\
        continuous_map (top,rh_tensor_rate_point_topology k s) v /\
        (!a b. a IN topspace top /\ b IN topspace top /\ v a = v b ==> a = b) /\
        continuous_map (top,euclideanreal) f
        ==> rh_tensor_rate_log_approx_approximable k s (topspace top) v f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN topspace top
                    ==> rh_tensor_rate_is_point (k:A ring) (s:S->bool)
                          ((v:B->(S)layout#(idx->A)->real) a) /\
                        RESTRICTION (rh_tensor_rate_objs k s) (v a) = v a`
  MP_TAC THENL
   [MP_TAC(MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE (ASSUME
      `continuous_map (top,rh_tensor_rate_point_topology (k:A ring) (s:S->bool))
                      (v:B->(S)layout#(idx->A)->real)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RH_TENSOR_RATE_POINT_TOPSPACE];
    REWRITE_TAC[FORALL_AND_THM; TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`] THEN
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`top:B topology`;
                 `\g:B->real. ?S c. FINITE S /\ S SUBSET rh_tensor_rate_objs (k:A ring) (s:S->bool) /\
                     !a. a IN topspace top
                         ==> g a = sum S (\z. c z * (v:B->(S)layout#(idx->A)->real) a z)`]
    RH_TENSOR_RATE_STONE_WEIERSTRASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `g:B->real` THEN
      DISCH_THEN(X_CHOOSE_THEN `S:((S)layout#(idx->A))->bool`
        (X_CHOOSE_THEN `c:(S)layout#(idx->A)->real` STRIP_ASSUME_TAC)) THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\a:B. sum (S:((S)layout#(idx->A))->bool)
                          (\z. (c:(S)layout#(idx->A)->real) z *
                               (v:B->(S)layout#(idx->A)->real) a z)` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:(S)layout#(idx->A)` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      SUBGOAL_THEN `(\a:B. (v:B->(S)layout#(idx->A)->real) a z) =
                    (\f:(S)layout#(idx->A)->real. f z) o v` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_TENSOR_RATE_POINT_CONTINUOUS_EVAL];
      X_GEN_TAC `d:real` THEN
      MAP_EVERY EXISTS_TAC [`{tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)}`;
                            `\z:(S)layout#(idx->A). d:real`] THEN
      ASM_SMT_TAC[FINITE_SING; RH_TENSOR_RATE_OBJS_CLAUSES; SUM_SING;
        rh_tensor_rate_is_point];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_TENSOR_RATE_SPAN_ADD];
      MAP_EVERY X_GEN_TAC [`g1:B->real`; `g2:B->real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `S1:((S)layout#(idx->A))->bool`
           (X_CHOOSE_THEN `c1:(S)layout#(idx->A)->real` STRIP_ASSUME_TAC))
        (X_CHOOSE_THEN `S2:((S)layout#(idx->A))->bool`
           (X_CHOOSE_THEN `c2:(S)layout#(idx->A)->real` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`topspace top:B->bool`; `rh_tensor_rate_objs (k:A ring) (s:S->bool)`;
                     `v:B->(S)layout#(idx->A)->real`;
                     `tr_schanuel_tensor_price_obj_mul (k:A ring):
                        (S)layout#(idx->A)->(S)layout#(idx->A)->(S)layout#(idx->A)`;
                     `S1:((S)layout#(idx->A))->bool`; `c1:(S)layout#(idx->A)->real`;
                     `S2:((S)layout#(idx->A))->bool`; `c2:(S)layout#(idx->A)->real`]
        RH_TENSOR_RATE_SPAN_MUL) THEN
      ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES] THEN
      ASM_SMT_TAC[RH_TENSOR_RATE_POINT_MUL];
      MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?z. z IN rh_tensor_rate_objs (k:A ring) (s:S->bool) /\
                        ~((v:B->(S)layout#(idx->A)->real) a z = v b z)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(v:B->(S)layout#(idx->A)->real) a = v b` MP_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RESTRICTION];
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `\a:B. (v:B->(S)layout#(idx->A)->real) a z` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`{z:(S)layout#(idx->A)}`; `\z:(S)layout#(idx->A). &1`] THEN
      ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING; REAL_MUL_LID]];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[rh_tensor_rate_log_approx_approximable] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->real`; `e / &2`]) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->real` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `S:((S)layout#(idx->A))->bool`
       (X_CHOOSE_THEN `c:(S)layout#(idx->A)->real` STRIP_ASSUME_TAC)) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `topspace top:B->bool`;
                 `v:B->(S)layout#(idx->A)->real`; `c:(S)layout#(idx->A)->real`;
                 `S:((S)layout#(idx->A))->bool`] RH_TENSOR_RATE_LOG_APPROX_SUM) THEN
  ASM_REWRITE_TAC[rh_tensor_rate_log_approx_approximable] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_SMT_TAC[]);;

let RH_TENSOR_RATE_LOG_APPROX_DETECT = prove
 (`!(k:A ring) (s:S->bool) ph c.
        field k /\ FINITE s /\ ~(s = {}) /\
        ph IN topspace (rh_tensor_rate_point_topology k s) /\
        closed_in (rh_tensor_rate_point_topology k s) c /\
        (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
               ~(x = tr_schanuel_tensor_price_obj_zero k) /\
               ~(y = tr_schanuel_tensor_price_obj_zero k) /\
               (!ps. ps IN c ==> ps x <= ps y)
               ==> ph x <= ph y)
        ==> ph IN c`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_tensor_rate_point_topology (k:A ring) (s:S->bool)`;
                 `c:((S)layout#(idx->A)->real)->bool`;
                 `{ph:(S)layout#(idx->A)->real}`; `&0`; `&1`] URYSOHN_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPACT_HAUSDORFF_OR_REGULAR_IMP_NORMAL_SPACE;
     RH_TENSOR_RATE_POINT_COMPACT_SPACE; RH_TENSOR_RATE_POINT_HAUSDORFF; CLOSED_IN_HAUSDORFF_SING;
     DISJOINT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((S)layout#(idx->A)->real)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `rh_tensor_rate_point_topology (k:A ring) (s:S->bool)`;
                 `\p:(S)layout#(idx->A)->real. p`;
                 `\p:(S)layout#(idx->A)->real. (g:((S)layout#(idx->A)->real)->real) p - &1 / &2`]
    RH_TENSOR_RATE_LOG_APPROX_ALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_POINT_COMPACT_SPACE; CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_CONST;
      CONTINUOUS_MAP_IN_SUBTOPOLOGY];
    ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_log_approx_approximable] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &4`) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(S)layout#(idx->A)` (X_CHOOSE_THEN `y:(S)layout#(idx->A)`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!ps:(S)layout#(idx->A)->real.
                  ps IN topspace (rh_tensor_rate_point_topology (k:A ring) (s:S->bool))
                  ==> &0 < ps x /\ &0 < ps y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_POINT_TOPSPACE; RH_TENSOR_RATE_POINT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(S)layout#(idx->A)->real) x <= ph y` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `ps:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ps IN topspace (rh_tensor_rate_point_topology (k:A ring) (s:S->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[CLOSED_IN_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:((S)layout#(idx->A)->real)->real) ps = &0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (ps:(S)layout#(idx->A)->real) x /\ &0 < ps y` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `(ps:(S)layout#(idx->A)->real) IN topspace (rh_tensor_rate_point_topology (k:A ring) (s:S->bool))`) o
      SPEC `ps:(S)layout#(idx->A)->real` o check (let tm = `abs:real->real` in fun th ->
      is_forall(concl th) && can (find_term (fun t -> t = tm)) (concl th))) THEN
    MP_TAC(ISPECL [`(ps:(S)layout#(idx->A)->real) y`; `(ps:(S)layout#(idx->A)->real) x`]
      LIB_RLOG_MONO_LT) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(g:((S)layout#(idx->A)->real)->real) ph = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (ph:(S)layout#(idx->A)->real) x /\ &0 < ph y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
    `(ph:(S)layout#(idx->A)->real) IN topspace (rh_tensor_rate_point_topology (k:A ring) (s:S->bool))`) o
    SPEC `ph:(S)layout#(idx->A)->real` o check (let tm = `abs:real->real` in fun th ->
    is_forall(concl th) && can (find_term (fun t -> t = tm)) (concl th))) THEN
  MP_TAC(ISPECL [`(ph:(S)layout#(idx->A)->real) x`; `(ph:(S)layout#(idx->A)->real) y`]
    LIB_RLOG_MONO_LE) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
