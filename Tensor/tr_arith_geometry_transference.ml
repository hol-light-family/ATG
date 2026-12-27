(* ========================================================================= *)
(* A transference principle with polynomial loss: inhomogeneous              *)
(* approximation by a subgroup of R^n from dual obstructions.                *)
(*                                                                           *)
(* The transference law is the theorem                                       *)
(*   TR_ARITH_TRANSFER_LAWS_REAL: for an additive subgroup G of the          *)
(*     functions on a finite index set s, a point x and H > 0, if every y    *)
(*     with norm y <= H that is integral on G has y dot x within 1/8 of an   *)
(*     integer, then some z IN G has norm(z - x) <= CARD s ^ 2 / H, the dot  *)
(*     product being the sum over s and the norm the sup norm over s.        *)
(*                                                                           *)
(* ENCODING. Vectors are functions B->real whose values matter on s only.    *)
(* The subgroup G is a set of such functions containing 0 and closed under   *)
(* the pointwise addition and negation.                                      *)
(*                                                                           *)
(* PROOF. Vectors are functions K->real on a finite set s, the dot product   *)
(* being the sum over s. TR_ARITH_TRANSFER_CORE is an induction on the size  *)
(* m of an orthonormal frame of a subspace V that contains the subgroup L    *)
(* and the point. If some nonzero w in V is in L and short, or is orthogonal *)
(* to L, the problem is projected to the hyperplane of V orthogonal to w     *)
(* (TR_ARITH_TRANSFER_PROJECT; its frame comes from a Householder reflection *)
(* in TR_ARITH_TRANSFER_FRAME_HYPERPLANE). Otherwise L is a lattice of V     *)
(* (TR_ARITH_TRANSFER_LATTICE_BASIS, by                                      *)
(* REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS of                        *)
(* ANT/discrete_subgroups.ml); MINKOWSKI_LINEAR_FORMS of ANT/linear_forms.ml *)
(* gives a short nonzero dual vector (TR_ARITH_TRANSFER_SHORT_DUAL), made    *)
(* primitive (TR_ARITH_TRANSFER_PRIMITIVE), and the induction hypothesis is  *)
(* applied to the part of L orthogonal to it (TR_ARITH_TRANSFER_RESTRICT).   *)
(* TR_ARITH_TRANSFER_FULL_CORE takes V to be the whole space; the law        *)
(* follows from it with h = H / sqrt n, n = CARD s.                          *)
(*                                                                           *)
(* Priority: prioritize_real(); every arithmetic variable is typed anyway.   *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 45 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/discrete_subgroups.ml";;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/ringtheory.ml";;
needs "Multivariate/complex_ring.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_ARITH_TRANSFER_SUBGROUP_INTEGER_MUL = prove
 (`!(L:(K->real)->bool) n x.
        (\i. &0) IN L /\
        (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\
        (!y. y IN L ==> (\i. --(y i)) IN L) /\
        integer n /\ x IN L
        ==> (\i. n * x i) IN L`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS_CLOS; real_sub]);;

let TR_ARITH_TRANSFER_SUBGROUP_SUB = prove
 (`!(L:(K->real)->bool) x y.
        (\i. &0) IN L /\
        (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\
        (!y. y IN L ==> (\i. --(y i)) IN L) /\
        x IN L /\ y IN L
        ==> (\i. x i - y i) IN L`,
  ASM_SIMP_TAC[real_sub]);;

let TR_ARITH_TRANSFER_NEAR_SMALL = prove
 (`!r n. integer n /\ abs(r - n) <= &1 / &8 /\ abs r <= &1 / &2
         ==> abs r <= &1 / &8`,
  ASM_SMT_TAC[REAL_ABS_INTEGER_LEMMA]);;

let TR_ARITH_TRANSFER_INTERPOLATE = prove
 (`!t a d m k.
        &0 <= t /\ t <= &1 /\ abs d <= &1 / &8 /\
        integer m /\ abs((a + t * d) - m) <= &1 / &8 /\
        integer k /\ abs((a + (t - &1) * d) - k) <= &1 / &8
        ==> abs(a - m) <= &1 / &8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs((a + (t - &1) * d) - m) <= &1 / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_NEAR_SMALL THEN
    EXISTS_TAC `k - m:real` THEN ASM_SMT_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a - m = (&1 - t) * ((a + t * d) - m) + t * ((a + (t - &1) * d) - m)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 - t) * (&1 / &8) + t * (&1 / &8)` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `t <= &1 ==> abs(&1 - t) = &1 - t`;
    REAL_ARITH `&0 <= t ==> abs t = t`] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let TR_ARITH_TRANSFER_DOT_EXPAND = prove
 (`!s (t:A->bool) (c:A->real) (e:A->K->real) y z.
        FINITE s /\ FINITE t /\
        (!i. i IN s ==> y i = sum t (\k. c k * e k i))
        ==> sum s (\i. y i * z i) = sum t (\k. c k * sum s (\i. e k i * z i))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum s (\i. sum t (\k. (c:A->real) k * (e:A->K->real) k i * (z:K->real) i))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; SUM_RMUL];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[SUM_EQ; SUM_LMUL]]);;

let TR_ARITH_TRANSFER_FRAME_DOT = prove
 (`!s m (e:num->K->real) y z.
        FINITE s /\
        (!i. i IN s
             ==> y i = sum {k | k < m} (\k. sum s (\l. y l * e k l) * e k i))
        ==> sum s (\i. y i * z i) =
            sum {k | k < m}
                (\k. sum s (\l. y l * e k l) * sum s (\l. e k l * z l))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_ARITH_TRANSFER_DOT_EXPAND THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT]);;

let TR_ARITH_TRANSFER_FRAME_COEFF = prove
 (`!s m (e:num->K->real) (a:num->real) y j.
        FINITE s /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        (!i. i IN s ==> y i = sum {k | k < m} (\k. a k * e k i)) /\ j < m
        ==> sum s (\l. y l * e j l) = a j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `{k:num | k < m}`; `a:num->real`;
                 `e:num->K->real`; `y:K->real`; `(e:num->K->real) j`]
    TR_ARITH_TRANSFER_DOT_EXPAND) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {k | k < m} (\k. (a:num->real) k * (if k = j then &1 else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_MUL_RID; COND_RAND; SUM_DELTA; IN_ELIM_THM]]);;

let TR_ARITH_TRANSFER_FRAME_SPAN = prove
 (`!s m (e:num->K->real) x.
        FINITE s /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0)
        ==> ((!i. i IN s
                  ==> x i = sum {k | k < m} (\k. sum s (\l. x l * e k l) * e k i)) <=>
             (?a. !i. i IN s ==> x i = sum {k | k < m} (\k. a k * e k i)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\k. sum s (\l. (x:K->real) l * (e:num->K->real) k l)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `a:num->real`) THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_COEFF THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]]);;

let TR_ARITH_TRANSFER_SUM_SWAP_MUL = prove
 (`!(t:A->bool) (u:B->bool) (c:A->real) (d:A->B->real) (f:B->real).
        FINITE t /\ FINITE u
        ==> sum t (\r. c r * sum u (\k. d r k * f k)) =
            sum u (\k. sum t (\r. c r * d r k) * f k)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum t (\r. sum u (\k. (c:A->real) r * (d:A->B->real) r k * (f:B->real) k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[SUM_LMUL]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[SUM_EQ; SUM_RMUL]);;

let TR_ARITH_TRANSFER_FRAME_SUM = prove
 (`!s m (e:num->K->real) (t:A->bool) (c:A->real) (y:A->K->real).
        FINITE s /\ FINITE t /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        (!r. r IN t
             ==> !i. i IN s
                     ==> y r i =
                         sum {k | k < m} (\k. sum s (\l. y r l * e k l) * e k i))
        ==> !i. i IN s
                ==> sum t (\r. c r * y r i) =
                    sum {k | k < m}
                      (\k. sum s (\l. sum t (\r. c r * y r l) * e k l) * e k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `m:num`; `e:num->K->real`;
                 `\i. sum t (\r. (c:A->real) r * (y:A->K->real) r i)`]
    TR_ARITH_TRANSFER_FRAME_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\k. sum t (\r. (c:A->real) r *
                     sum s (\l. (y:A->K->real) r l * (e:num->K->real) k l))` THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `sum t (\r. (c:A->real) r *
       sum {k | k < m} (\k. sum s (\l. (y:A->K->real) r l * (e:num->K->real) k l) *
                            e k i))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_ARITH_TRANSFER_SUM_SWAP_MUL THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT]);;

let TR_ARITH_TRANSFER_FRAME_LINEAR = prove
 (`!s m (e:num->K->real) x y a b.
        FINITE s /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        (!i. i IN s
             ==> x i = sum {k | k < m} (\k. sum s (\l. x l * e k l) * e k i)) /\
        (!i. i IN s
             ==> y i = sum {k | k < m} (\k. sum s (\l. y l * e k l) * e k i))
        ==> !i. i IN s
                ==> a * x i + b * y i =
                    sum {k | k < m}
                      (\k. sum s (\l. (a * x l + b * y l) * e k l) * e k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `m:num`; `e:num->K->real`;
                 `\i. a * (x:K->real) i + b * (y:K->real) i`]
    TR_ARITH_TRANSFER_FRAME_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `\k. a * sum s (\l. (x:K->real) l * (e:num->K->real) k l) +
                  b * sum s (\l. (y:K->real) l * e k l)` THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; GSYM REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_LMUL]);;

let TR_ARITH_TRANSFER_DOT_REFLECT_EXPAND = prove
 (`!s (x:K->real) y v p q.
        FINITE s
        ==> sum s (\i. (x i - p * v i) * (y i - q * v i)) =
            sum s (\i. x i * y i) - q * sum s (\i. x i * v i) -
            p * sum s (\i. y i * v i) + (p * q) * sum s (\i. v i * v i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\i. ((x:K->real) i - p * v i) * (y i - q * v i)) =
    (\i. ((x i * y i - q * (x i * v i)) - p * (y i * v i)) +
         (p * q) * (v i * v i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_LMUL]);;

let TR_ARITH_TRANSFER_DOT_SUB_LINEAR = prove
 (`!s (x:K->real) y v p.
        FINITE s
        ==> sum s (\i. (x i - p * v i) * y i) =
            sum s (\i. x i * y i) - p * sum s (\i. y i * v i) /\
            sum s (\i. y i * (x i - p * v i)) =
            sum s (\i. y i * x i) - p * sum s (\i. y i * v i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `(x - p * v) * y = x * y - p * (y * v:real)`;
    REAL_ARITH `y * (x - p * v) = y * x - p * (y * v:real)`; SUM_SUB; SUM_LMUL]);;

let TR_ARITH_TRANSFER_REFLECTION = prove
 (`!s (a:K->real) b.
        FINITE s /\ sum s (\i. a i * a i) = &1 /\ sum s (\i. b i * b i) = &1
        ==> ?R. (!x y. sum s (\i. R x i * R y i) = sum s (\i. x i * y i)) /\
                (!x y. sum s (\i. R x i * y i) = sum s (\i. x i * R y i)) /\
                (!x i. i IN s ==> R (R x) i = x i) /\
                (!i. i IN s ==> R a i = b i) /\
                (!x. ?l. !i. R x i = x i - l * (a i - b i)) /\
                (!x y. (!i. i IN s ==> x i = y i)
                       ==> !i. i IN s ==> R x i = R y i) /\
                (!(t:num->bool) c y i.
                     FINITE t
                     ==> R (\j. sum t (\r. c r * y r j)) i =
                         sum t (\r. c r * R (y r) i))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = sum s (\i. ((a:K->real) i - b i) * (a i - b i))` THEN
  EXISTS_TAC
   `\(x:K->real) i. x i - (&2 * sum s (\l. x l * (a l - b l)) / q) *
                         ((a:K->real) i - b i)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[TR_ARITH_TRANSFER_DOT_REFLECT_EXPAND] THEN
    ASM_CASES_TAC `q = &0` THEN ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_LZERO;
      REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_ADD_RID] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ABBREV_TAC `X = sum s (\l. (x:K->real) l * (a l - b l))` THEN
    ABBREV_TAC `Y = sum s (\l. (y:K->real) l * (a l - b l))` THEN
    UNDISCH_TAC `~(q = &0)` THEN CONV_TAC REAL_FIELD;
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR] THEN
    ASM_CASES_TAC `q = &0` THEN ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_LZERO;
      REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ABBREV_TAC `X = sum s (\l. (x:K->real) l * (a l - b l))` THEN
    UNDISCH_TAC `~(q = &0)` THEN CONV_TAC REAL_FIELD;
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q = &0` THENL
     [ASM_SMT_TAC[SUM_POS_EQ_0; REAL_LE_SQUARE;
       REAL_ENTIRE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_SUB_LDISTRIB; SUM_SUB] THEN
    SUBGOAL_THEN `q = &2 - &2 * sum s (\i. (a:K->real) i * b i)`
    ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      REWRITE_TAC[REAL_ARITH
       `(x - y) * (x - y) = (x * x - &2 * (x * y)) + y * y:real`] THEN
      ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_LMUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~(q = &0)` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `P = sum s (\i. (a:K->real) i * b i)` THEN
    CONV_TAC REAL_FIELD;
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `sum s (\l. sum t (\r. (c:num->real) r * (y:num->K->real) r l) *
                 ((a:K->real) l - b l)) =
      sum t (\r. c r * sum s (\l. y r l * (a l - b l)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_ARITH_TRANSFER_SUM_SWAP_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `c * (y - (&2 * z / q) * v) = c * y - (c * z) * (&2 / q * v)`; SUM_SUB;
      SUM_RMUL; real_div] THEN REAL_ARITH_TAC]);;

let TR_ARITH_TRANSFER_SUM_DELTA_FUN = prove
 (`!(s:A->bool) a (f:A->real).
        sum s (\k. if k = a then f k else &0) = if a IN s then f a else &0`,
  ASM_SMT_TAC[SUM_EQ; SUM_DELTA]);;

let TR_ARITH_TRANSFER_FRAME_VECTOR = prove
 (`!s m (e:num->K->real) j.
        FINITE s /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        j < m
        ==> !i. i IN s
                ==> e j i =
                    sum {k | k < m} (\k. sum s (\l. e j l * e k l) * e k i)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {k | k < m} (\k. if k = j then (e:num->K->real) k i else &0)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[TR_ARITH_TRANSFER_SUM_DELTA_FUN; IN_ELIM_THM];
    MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[]]);;

let TR_ARITH_TRANSFER_FRAME_EQ = prove
 (`!s m (e:num->K->real) x y.
        (!i. i IN s ==> y i = x i) /\
        (!i. i IN s
             ==> x i = sum {k | k < m} (\k. sum s (\l. x l * e k l) * e k i))
        ==> !i. i IN s
                ==> y i = sum {k | k < m} (\k. sum s (\l. y l * e k l) * e k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. sum s (\l. (y:K->real) l * (e:num->K->real) k l) =
        sum s (\l. x l * e k l)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[SUM_EQ];
    ASM_SMT_TAC[]]);;

(* Assumes the conjuncts of the hypothesis of the goal, each under its label ("" for none). *)
let TR_ARITH_TRANSFER_LABELS_TAC labs =
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> if l = "" then ASSUME_TAC c else LABEL_TAC l c)
                                 (zip labs (CONJUNCTS th)));;

let TR_ARITH_TRANSFER_FRAME_HYPERPLANE = prove
 (`!s m (e:num->K->real) w.
        FINITE s /\ (!j k. j < SUC m /\ k < SUC m ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        (!i. i IN s ==> w i = sum {k | k < SUC m} (\k. sum s (\l. w l * e k l) * e k i)) /\
        ~(sum s (\i. w i * w i) = &0)
        ==> ?f. (!j k. j < m /\ k < m ==> sum s (\i. f j i * f k i) = if j = k then &1 else &0) /\
                !x. (!i. i IN s ==> x i = sum {k | k < m} (\k. sum s (\l. x l * f k l) * f k i)) <=>
                    (!i. i IN s ==> x i = sum {k | k < SUC m} (\k. sum s (\l. x l * e k l) * e k i)) /\ sum s (\i. x i * w i) = &0`,
  REPEAT GEN_TAC THEN TR_ARITH_TRANSFER_LABELS_TAC [""; "orth"; ""; ""] THEN
  ABBREV_TAC `nw = sqrt(sum s (\i. (w:K->real) i * w i))` THEN
  SUBGOAL_THEN `&0 < nw /\ nw * nw = sum s (\i. (w:K->real) i * w i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LT; SQRT_POW_2; SUM_POS_LE; REAL_LE_SQUARE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:K->bool`; `(e:num->K->real) m`; `\i. (w:K->real) i / nw`]
    TR_ARITH_TRANSFER_REFLECTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[];
      REWRITE_TAC[real_div; REAL_ARITH `(a * b) * (c * b) = (a * c) * (b * b:real)`; SUM_RMUL] THEN
      UNDISCH_TAC `nw * nw = sum s (\i. (w:K->real) i * w i)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `&0 < nw` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(K->real)->(K->real)` MP_TAC) THEN
  TR_ARITH_TRANSFER_LABELS_TAC [""; ""; ""; ""; "Rlin"; ""; "Rsum"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  SUBGOAL_THEN
   `!j. j < SUC m
        ==> !i. i IN s
                ==> (e:num->K->real) j i =
                    sum {k | k < SUC m} (\k. sum s (\l. e j l * e k l) * e k i)`
  (LABEL_TAC "evec") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_VECTOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (e:num->K->real) m i - (w:K->real) i / nw =
            sum {k | k < SUC m}
              (\k. sum s (\l. (e m l - w l / nw) * e k l) * e k i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `\i. &1 * (e:num->K->real) m i + --inv
      nw * (w:K->real) i` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "evec" MATCH_MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. (!i. i IN s
             ==> x i = sum {k | k < SUC m}
                         (\k. sum s (\l. x l * (e:num->K->real) k l) * e k i))
        ==> (!i. i IN s
                 ==> (R:(K->real)->(K->real)) x i =
                     sum {k | k < SUC m} (\k. sum s (\l. R x l * e k l) * e k i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
    USE_THEN "Rlin" (X_CHOOSE_TAC `l:real` o SPEC `x:K->real`) THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `\i. &1 * (x:K->real) i + --l *
      ((e:num->K->real) m i - (w:K->real) i / nw)` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. sum s (\i. (R:(K->real)->(K->real)) x i * (e:num->K->real) m i) =
        sum s (\i. x i * (w:K->real) i) / nw`
  (LABEL_TAC "Rem") THENL
   [X_GEN_TAC `x:K->real` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    TRANS_TAC EQ_TRANS `sum s (\i. (x:K->real) i * ((w:K->real) i / nw))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      REWRITE_TAC[real_div; REAL_MUL_ASSOC; SUM_RMUL]];
    ALL_TAC] THEN
  EXISTS_TAC `\k. (R:(K->real)->(K->real)) ((e:num->K->real) k)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "orth" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:K->real` THEN EQ_TAC THENL
  [DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (R:(K->real)->(K->real)) x i =
            sum {k | k < m}
              (\k. sum s (\l. (x:K->real) l * R ((e:num->K->real) k) l) * e k i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(R:(K->real)->(K->real))
        (\j. sum {k | k < m}
               (\k. sum s (\l. (x:K->real) l * R ((e:num->K->real) k) l) *
                    R (e k) j)) i` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "Rsum" (MP_TAC o ISPECL [`{k:num | k < m}`;
      `\k. sum s (\l. (x:K->real) l * (R:(K->real)->(K->real))
                        ((e:num->K->real) k) l)`;
      `\k. (R:(K->real)->(K->real)) ((e:num->K->real) k)`; `i:K`]) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
   SUBGOAL_THEN
   `!i. i IN s
        ==> (R:(K->real)->(K->real)) x i =
            sum {k | k < SUC m} (\k. sum s (\l. R x l * (e:num->K->real) k l) * e k i)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `\i. sum {k | k < m} (\r. sum s (\l.
      (x:K->real) l * (R:(K->real)->(K->real)) ((e:num->K->real) r) l) * e r i)` THEN
    REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_SUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT;
      IN_ELIM_THM] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    USE_THEN "evec" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
   CONJ_TAC THENL
   [(MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `(R:(K->real)->(K->real)) (R x)` THEN
     CONJ_TAC) THEN ASM_SMT_TAC[];
    USE_THEN "Rem" (MP_TAC o SPEC `x:K->real`) THEN
  MP_TAC(ISPECL [`s:K->bool`; `{k:num | k < m}`;
    `\k. sum s (\l. (x:K->real) l * (R:(K->real)->(K->real))
                      ((e:num->K->real) k) l)`;
    `e:num->K->real`; `(R:(K->real)->(K->real)) x`; `(e:num->K->real) m`]
    TR_ARITH_TRANSFER_DOT_EXPAND) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
   `sum {k | k < m}
      (\k. sum s (\l. (x:K->real) l * (R:(K->real)->(K->real))
                        ((e:num->K->real) k) l) *
           sum s (\i. e k i * e m i)) = &0`
  SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_RING `y = &0 ==> x * y = &0`) THEN
      USE_THEN "orth" (MP_TAC o SPECL [`k:num`; `m:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
      UNDISCH_TAC `&0 < nw` THEN CONV_TAC REAL_FIELD]];
   STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (R:(K->real)->(K->real)) x i =
            sum {k | k < SUC m} (\k. sum s (\l. R x l * (e:num->K->real) k l) * e k i)`
  (LABEL_TAC "Rx") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (R:(K->real)->(K->real)) x i =
            sum {k | k < m} (\k. sum s (\l. R x l * (e:num->K->real) k l) * e k i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REMOVE_THEN "Rx" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(i:K) IN s`)]) THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; real_div; REAL_MUL_LZERO; REAL_ADD_RID];
    ALL_TAC] THEN
   MP_TAC(ISPECL [`s:K->bool`; `m:num`;
    `\k. (R:(K->real)->(K->real)) ((e:num->K->real) k)`; `x:K->real`]
    TR_ARITH_TRANSFER_FRAME_SPAN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "orth" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `\k. sum s (\l. (R:(K->real)->(K->real)) x l * (e:num->K->real) k l)` THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `(R:(K->real)->(K->real)) (R x) i` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(R:(K->real)->(K->real))
      (\j. sum {k | k < m}
             (\k. sum s (\l. R x l * (e:num->K->real) k l) * e k j)) i` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "Rsum" (MP_TAC o ISPECL [`{k:num | k < m}`;
    `\k. sum s (\l. (R:(K->real)->(K->real)) x l * (e:num->K->real) k l)`;
    `e:num->K->real`; `i:K`]) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let TR_ARITH_TRANSFER_CUBE_LEMMA = prove
 (`!m. &m pow 3 + (&m + &1) pow 2 <= (&m + &1) pow 3`,
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let TR_ARITH_TRANSFER_COMBINE = prove
 (`!m s h (w:K->real) v.
        FINITE s /\ &0 < h /\ ~(sum s (\i. w i * w i) = &0) /\
        sum s (\i. (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i) *
                   (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i)) *
        h pow 2 <= &m pow 3 /\
        sum s (\i. w i * v i) pow 2 * h pow 2 <=
        &(SUC m) pow 2 * sum s (\i. w i * w i)
        ==> sum s (\i. v i * v i) * h pow 2 <= &(SUC m) pow 3`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `FINITE(s:K->bool)` THEN ASM_SIMP_TAC[TR_ARITH_TRANSFER_DOT_REFLECT_EXPAND] THEN
  SUBGOAL_THEN `sum s (\i. (w:K->real) i * v i) = sum s (\i. v i * w i)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum s (\i. (w:K->real) i * w i)` MP_TAC THENL
   [MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE];
    ALL_TAC] THEN
  ABBREV_TAC `ww = sum s (\i. (w:K->real) i * w i)` THEN
  ABBREV_TAC `vw = sum s (\i. (v:K->real) i * w i)` THEN
  ABBREV_TAC `vv = sum s (\i. (v:K->real) i * v i)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ww` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `vv * h pow 2 =
    (vv - vw / ww * vw - vw / ww * vw + (vw / ww * vw / ww) * ww) * h pow 2 +
    (vw pow 2 * h pow 2) / ww`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < ww` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_TRANSFER_CUBE_LEMMA; REAL_LE_LDIV_EQ]);;

let TR_ARITH_TRANSFER_ORTH_REAL = prove
 (`!a q h M.
        &0 < h /\ &1 <= M /\ &0 < q /\
        (!t. t pow 2 * q <= M * h pow 2
             ==> ?n. integer n /\ abs(t * a - n) <= &1 / &8)
        ==> a pow 2 * h pow 2 <= q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `a = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(&2 * a)`) THEN ANTS_TAC THENL
   [SUBGOAL_THEN `&0 < (&2 * a) pow 2` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2; REAL_LT_SQUARE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_INV; REAL_ARITH `inv x * q = q / x`; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `a pow 2 * h pow 2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(M * h pow 2) * (&2 * a) pow 2 =
                  (&4 * M) * (a pow 2 * h pow 2)` SUBST1_TAC THENL
     [CONV_TAC REAL_RING; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2 * a) * a = &1 / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `~(a = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_TRANSFER_NEAR_SMALL]);;

let TR_ARITH_TRANSFER_RESIDUE_REAL = prove
 (`!a q h M.
        &0 < h /\ &1 <= M /\ &0 <= q /\ abs a <= &1 / &8 /\
        (!c. integer c /\ c pow 2 * q <= M * h pow 2
             ==> ?n. integer n /\ abs(c * a - n) <= &1 / &8)
        ==> a pow 2 * h pow 2 <= q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `a = &0` THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = floor(inv(&4 * abs a)) + &1` THEN
  MP_TAC(SPEC `inv(&4 * abs a)` FLOOR) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &4 < c * abs a /\ c * abs a <= &1 / &2` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LET_TRANS `inv(&4 * abs a) * abs a` THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < abs a` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[]];
      TRANS_TAC REAL_LE_TRANS `(inv(&4 * abs a) + &1) * abs a` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
        SUBGOAL_THEN `inv(&4 * abs a) * abs a = &1 / &4` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < abs a` THEN CONV_TAC REAL_FIELD;
          ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:real`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `c pow 2 * (a pow 2 * h pow 2)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `c pow 2 * (a pow 2 * h pow 2) = (c * abs a) pow 2 * h pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * h pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      TRANS_TAC REAL_LE_TRANS `(&1 / &2) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        CONV_TAC REAL_RAT_REDUCE_CONV];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_TRANSFER_NEAR_SMALL]);;

let TR_ARITH_TRANSFER_PROJECT_HYP = prove
 (`!s m (e:num->K->real) (f:num->K->real) h (L:(K->real)->bool) (x:K->real) (w:K->real).
  FINITE s /\ (!x. (!i. i IN s ==> x i = sum {k | k < m} (\k. sum s (\l. x l * f k l) * f k i)) <=> (!i. i IN s ==> x i = sum {k | k < SUC m} (\k. sum s (\l. x l * e k l) * e k i)) /\ sum s (\i. x i * w i) = &0) /\
  (!y. (!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &(SUC m) * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * x i) - n) <= &1 / &8))
  ==> (!y. (!i. i IN s ==> y i = sum {k | k < m} (\k. sum s (\l. y l * f k l) * f k i)) /\ (!z. z IN IMAGE (\v:K->real. (\i. (v:K->real) i - (sum (s:K->bool) (\i. v i * (w:K->real) i) / sum s (\i. w i * w i)) * w i)) L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &m * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * (x i - (sum s (\i. x i * w i) / sum s (\i. w i * w i)) * w i)) - n) <= &1 / &8))`,
  REPEAT GEN_TAC THEN TR_ARITH_TRANSFER_LABELS_TAC [""; ""; "test"] THEN
  X_GEN_TAC `y:K->real` THEN TR_ARITH_TRANSFER_LABELS_TAC [""; "yimg"; ""] THEN
  SUBGOAL_THEN `(!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\ sum s (\i. (y:K->real) i * w i) = &0` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:K->real. sum s (\i. (y:K->real) i * (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i)) = sum s (\i. y i * v i)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "test" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:K->real` THEN DISCH_TAC THEN
    REMOVE_THEN "yimg" (MP_TAC o SPEC `(\i. (z:K->real) i -
      (sum (s:K->bool) (\i. z i * (w:K->real) i) / sum s (\i. w i * w i)) * w i)`) THEN
    REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
     [EXISTS_TAC `z:K->real` THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[REAL_LE_POW_2]]);;

let TR_ARITH_TRANSFER_PROJ_SHIFT = prove
 (`!s (w:K->real) (x:K->real) (z:K->real) k (v:K->real).
  FINITE s /\ ~(sum s (\i. w i * w i) = &0) /\ (!i. v i = x i - z i - k * w i)
  ==> sum s (\i. (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i) * (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i)) = sum s (\i. ((x i - (sum s (\i. x i * w i) / sum s (\i. w i * w i)) * w i) - (z i - (sum s (\i. z i * w i) / sum s (\i. w i * w i)) * w i)) * ((x i - (sum s (\i. x i * w i) / sum s (\i. w i * w i)) * w i) - (z i - (sum s (\i. z i * w i) / sum s (\i. w i * w i)) * w i))) /\
      sum s (\i. w i * v i) = sum s (\i. w i * x i) - sum s (\i. w i * z i) - k * sum s (\i. w i * w i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sum s (\i. (v:K->real) i * w i) = sum s (\i. w i * v i) /\
    sum s (\i. (x:K->real) i * w i) = sum s (\i. w i * x i) /\
    sum s (\i. (z:K->real) i * w i) = sum s (\i. w i * z i)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\i. (w:K->real) i * v i) =
    sum s (\i. w i * x i) - sum s (\i. w i * z i) - k * sum s (\i. w i * w i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_LDISTRIB; REAL_ARITH `w * k * v = k * (w * v:real)`; SUM_SUB; SUM_LMUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:K` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `ww = sum s (\i. (w:K->real) i * w i)` THEN
  ABBREV_TAC `wx = sum s (\i. (w:K->real) i * x i)` THEN
  ABBREV_TAC `wz = sum s (\i. (w:K->real) i * z i)` THEN
  UNDISCH_TAC `~(ww = &0)` THEN CONV_TAC REAL_FIELD);;

let TR_ARITH_TRANSFER_FRAME_SCALE = prove
 (`!s m (e:num->K->real) x c.
        FINITE s /\
        (!j k. j < m /\ k < m
               ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\
        (!i. i IN s
             ==> x i = sum {k | k < m} (\k. sum s (\l. x l * e k l) * e k i))
        ==> !i. i IN s
                ==> c * x i =
                    sum {k | k < m} (\k. sum s (\l. (c * x l) * e k l) * e k i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `\i. c * (x:K->real) i + &0 * x i` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[]]);;

let TR_ARITH_TRANSFER_CASE1_REAL = prove
 (`!D ww h M.
        abs D <= &1 / &2 /\ &0 <= ww /\ ww * h pow 2 <= &4 * M pow 2
        ==> (D * ww) pow 2 * h pow 2 <= M pow 2 * ww`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(D * ww) pow 2 * h pow 2 = D pow 2 * (ww * (ww * h pow 2))`
  SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 / &4) * (ww * (&4 * M pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      TRANS_TAC REAL_LE_TRANS `(&1 / &2) pow 2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
        CONV_TAC REAL_RAT_REDUCE_CONV];
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

let TR_ARITH_TRANSFER_DOT_ADD_EXPAND = prove
 (`!s (x:K->real) y v p q.
        FINITE s
        ==> sum s (\i. (x i + p * v i) * (y i + q * v i)) =
            sum s (\i. x i * y i) + q * sum s (\i. x i * v i) +
            p * sum s (\i. y i * v i) + (p * q) * sum s (\i. v i * v i) /\
            sum s (\i. (x i + p * v i) * y i) =
            sum s (\i. x i * y i) + p * sum s (\i. v i * y i)`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `(\i. ((x:K->real) i + p * v i) * (y i + q * v i)) =
      (\i. x i * y i + q * (x i * v i) + p * (y i * v i) +
           (p * q) * (v i * v i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL];
    SUBGOAL_THEN
     `(\i. ((x:K->real) i + p * v i) * y i) = (\i. x i * y i + p * (v i * y i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL]]);;

let TR_ARITH_TRANSFER_PROJECT = prove
 (`!s h m (e:num->K->real) (L:(K->real)->bool) x w.
  FINITE s /\ &0 < h /\ (!(f:num->K->real) (M:(K->real)->bool) (u:K->real). (!j k. j < m /\ k < m ==> sum s (\i. f j i * f k i) = if j = k then &1 else &0) /\ ((\i. &0) IN M /\ (!y z. y IN M /\ z IN M ==> (\i. y i + z i) IN M) /\ (!y. y IN M ==> (\i. --(y i)) IN M)) /\ (!z. z IN M ==> (!i. i IN s ==> z i = sum {k | k < m} (\k. sum s (\l. z l * f k l) * f k i))) /\ (!i. i IN s ==> u i = sum {k | k < m} (\k. sum s (\l. u l * f k l) * f k i)) /\ (!y. (!i. i IN s ==> y i = sum {k | k < m} (\k. sum s (\l. y l * f k l) * f k i)) /\ (!z. z IN M ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &(m) * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * u i) - n) <= &1 / &8)) ==> ?z. z IN M /\ sum s (\i. (u i - z i) * (u i - z i)) * h pow 2 <= &(m) pow 3) /\
  (!j k. j < SUC m /\ k < SUC m ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\ (!z. z IN L ==> (!i. i IN s ==> z i = sum {k | k < SUC m} (\k. sum s (\l. z l * e k l) * e k i))) /\
  (!i. i IN s ==> x i = sum {k | k < SUC m} (\k. sum s (\l. x l * e k l) * e k i)) /\ (!y. (!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &(SUC m) * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * x i) - n) <= &1 / &8)) /\
  (!i. i IN s ==> w i = sum {k | k < SUC m} (\k. sum s (\l. w l * e k l) * e k i)) /\ ~(sum s (\i. w i * w i) = &0) /\
  (w IN L /\ sum s (\i. w i * w i) * h pow 2 <= &4 * &(SUC m) pow 2 \/ (!z. z IN L ==> sum s (\i. w i * z i) = &0))
  ==> ?z. z IN L /\ sum s (\i. (x i - z i) * (x i - z i)) * h pow 2 <= &(SUC m) pow 3`,
  REPEAT GEN_TAC THEN TR_ARITH_TRANSFER_LABELS_TAC
   [""; ""; "IH"; ""; ""; "add"; ""; ""; ""; "test"; ""; ""; "either"] THEN
  MP_TAC(SPEC_ALL TR_ARITH_TRANSFER_FRAME_HYPERPLANE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "fchar"))) THEN
  SUBGOAL_THEN
   `!v:K->real. sum s (\i. (\i. v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i) i *
                           w i) = &0`
  (LABEL_TAC "perp") THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
    UNDISCH_TAC `~(sum s (\i. (w:K->real) i * w i) = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:K->real.
      (!i. i IN s ==> v i = sum {k | k < SUC m} (\k. sum s (\l. v l * e k l) * e k i))
      ==> (!i. i IN s
               ==> (v i - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) * w i) =
                   sum {k | k < m}
                     (\k. sum s (\l. (v l - (sum s (\i. v i * w i) / sum s (\i. w i * w i)) *
                                           w l) * f k l) * f k i))`
  (LABEL_TAC "pspan") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "fchar" (MP_TAC o SPEC `(\i. (v:K->real) i -
      (sum (s:K->bool) (\i. v i * (w:K->real) i) / sum s (\i. w i * w i)) * w i)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN
      EXISTS_TAC `\i. &1 * (v:K->real) i + --(sum (s:K->bool) (\i. (v:K->real) i * (w:K->real) i) /
        sum s (\i. w i * w i)) * (w:K->real) i` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[]];
      USE_THEN "perp" (MP_TAC o SPEC `v:K->real`) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPECL
   [`f:num->K->real`;
    `IMAGE (\v:K->real. (\i. (v:K->real) i -
                             (sum (s:K->bool) (\i. v i * (w:K->real) i) / sum s (\i. w i * w i)) *
                             w i)) L`;
    `(\i. (x:K->real) i -
          (sum (s:K->bool) (\i. x i * (w:K->real) i) / sum s (\i. w i * w i)) * w i)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `\i:K. &0` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; SUM_0; real_div;
                      REAL_SUB_REFL];
      REWRITE_TAC[IN_IMAGE] THEN REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a:K->real` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
        (X_CHOOSE_THEN `b:K->real` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `\i. (a:K->real) i + b i` THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; REAL_ADD_RDISTRIB] THEN
        SIMP_TAC[SUM_ADD; ASSUME `FINITE(s:K->bool)`] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `y:K->real` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K->real` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `\i. --((a:K->real) i)` THEN CONJ_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; REAL_MUL_LNEG; SUM_NEG] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        ASM_SMT_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `y:K->real` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K->real` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      REWRITE_TAC[] THEN
      USE_THEN "pspan" MATCH_MP_TAC THEN ASM_SMT_TAC[];
      USE_THEN "pspan" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC TR_ARITH_TRANSFER_PROJECT_HYP THEN
      EXISTS_TAC `e:num->K->real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zz:K->real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:K->real` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  REMOVE_THEN "either" (DISJ_CASES_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "worth")) THENL
   [ABBREV_TAC `r = (sum s (\i. (w:K->real) i * x i) - sum s (\i. w i * z i)) /
                    sum s (\i. w i * w i)` THEN
    ABBREV_TAC `k = floor(r + &1 / &2)` THEN
    MP_TAC(SPEC `r + &1 / &2` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `\i. (z:K->real) i + k * w i` THEN CONJ_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TR_ARITH_TRANSFER_SUBGROUP_INTEGER_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_COMBINE THEN EXISTS_TAC `w:K->real` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:K->bool`; `w:K->real`; `x:K->real`; `z:K->real`; `k:real`;
      `\i. (x:K->real) i - ((z:K->real) i + k * (w:K->real) i)`]
      TR_ARITH_TRANSFER_PROJ_SHIFT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `sum s (\i. (w:K->real) i * x i) - sum s (\i. w i * z i) -
      k * sum s (\i. w i * w i) = (r - k) * sum s (\i. w i * w i)`
    SUBST1_TAC THENL
     [EXPAND_TAC "r" THEN
      UNDISCH_TAC `~(sum s (\i. (w:K->real) i * w i) = &0)` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_CASE1_REAL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE]];
    EXISTS_TAC `z:K->real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_ARITH_TRANSFER_COMBINE THEN EXISTS_TAC `w:K->real` THEN
  MP_TAC(ISPECL [`s:K->bool`; `w:K->real`; `x:K->real`; `z:K->real`; `&0`;
    `\i. (x:K->real) i - (z:K->real) i`] TR_ARITH_TRANSFER_PROJ_SHIFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  USE_THEN "worth" (SUBST1_TAC o C MATCH_MP (ASSUME `(z:K->real) IN L`)) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  TRANS_TAC REAL_LE_TRANS `sum s (\i. (w:K->real) i * w i)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_ORTH_REAL THEN
    EXISTS_TAC `&(SUC m)` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REMOVE_THEN "test" (MP_TAC o SPEC `\i. t * (w:K->real) i`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_SCALE THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `y:K->real` THEN DISCH_TAC THEN
          REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
          ASM_SMT_TAC[INTEGER_CLOSED];
          REWRITE_TAC[REAL_ARITH `(t * w) * (t * w) = t pow 2 * (w * w:real)`;
                      SUM_LMUL] THEN
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL]]];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE]]]]);;

let TR_ARITH_TRANSFER_RESTRICT = prove
 (`!s m (e:num->K->real) (f:num->K->real) h (L:(K->real)->bool) (x:K->real) (w:K->real) (z0:K->real).
  FINITE s /\ &0 < h /\ (!j k. j < SUC m /\ k < SUC m ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ (!x. (!i. i IN s ==> x i = sum {k | k < m} (\k. sum s (\l. x l * f k l) * f k i)) <=> (!i. i IN s ==> x i = sum {k | k < SUC m} (\k. sum s (\l. x l * e k l) * e k i)) /\ sum s (\i. x i * w i) = &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\
  (!y. (!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &(SUC m) * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * x i) - n) <= &1 / &8)) /\
  (!i. i IN s ==> w i = sum {k | k < SUC m} (\k. sum s (\l. w l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. w i * z i))) /\
  sum s (\i. w i * w i) <= h pow 2 /\ abs(sum s (\i. w i * x i)) <= &1 / &8 /\
  z0 IN L /\ sum s (\i. w i * z0 i) = &1
  ==> (!y. (!i. i IN s ==> y i = sum {k | k < m} (\k. sum s (\l. y l * f k l) * f k i)) /\ (!z. z IN {z | z IN L /\ sum s (\i. (w:K->real) i * z i) = &0} ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &m * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * (x i - (sum s (\i. x i * w i) / sum s (\i. w i * w i)) * w i)) - n) <= &1 / &8))`,
  REPEAT GEN_TAC THEN TR_ARITH_TRANSFER_LABELS_TAC
   [""; ""; ""; "fchar"; ""; ""; ""; "test"; ""; ""; ""; ""; ""; ""] THEN
  X_GEN_TAC `y:K->real` THEN TR_ARITH_TRANSFER_LABELS_TAC [""; "yint"; ""] THEN
  SUBGOAL_THEN `(!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\ sum s (\i. (y:K->real) i * w i) = &0` STRIP_ASSUME_TAC
  THENL
   [REMOVE_THEN "fchar" (MP_TAC o SPEC `y:K->real`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum s (\i. (y:K->real) i * (x i - (sum s (\i. x i * w i) / sum s (\i. w i * w i)) * w i)) = sum s (\i. y i * x i)`
  SUBST1_TAC THENL
   [SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t k. integer k /\ sum s (\i. (y:K->real) i * z0 i) + t = k /\ abs t <= &1
          ==> ?n. integer n /\
                  abs((sum s (\i. y i * x i) + t * sum s (\i. (w:K->real) i * x i)) - n)
                  <= &1 / &8`
  (LABEL_TAC "step") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:K->bool`; `y:K->real`; `x:K->real`; `w:K->real`; `t:real`;
                   `t:real`] TR_ARITH_TRANSFER_DOT_ADD_EXPAND) THEN
    MP_TAC(ISPECL [`s:K->bool`; `y:K->real`; `y:K->real`; `w:K->real`; `t:real`;
                   `t:real`] TR_ARITH_TRANSFER_DOT_ADD_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    USE_THEN "test" (MP_TAC o SPEC `\i. (y:K->real) i + t * (w:K->real) i`) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN
        EXISTS_TAC `\i. &1 * (y:K->real) i + t * (w:K->real) i` THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [REAL_ARITH_TAC;
          MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[]];
        X_GEN_TAC `v:K->real` THEN DISCH_TAC THEN
        ABBREV_TAC `mu = sum s (\i. (w:K->real) i * v i)` THEN
        SUBGOAL_THEN `integer mu` ASSUME_TAC THENL
         [ASM_SMT_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(\i. (v:K->real) i - mu * z0 i) IN
          {z | z IN L /\ sum s (\i. (w:K->real) i * z i) = &0}`
        ASSUME_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
           [MATCH_MP_TAC TR_ARITH_TRANSFER_SUBGROUP_SUB THEN
            ASM_SIMP_TAC[TR_ARITH_TRANSFER_SUBGROUP_INTEGER_MUL];
            ASM_SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR] THEN
            REAL_ARITH_TAC];
          ALL_TAC] THEN
        USE_THEN "yint" (MP_TAC o C MATCH_MP
          (ASSUME `(\i. (v:K->real) i - mu * z0 i) IN
                   {z | z IN L /\ sum s (\i. (w:K->real) i * z i) = &0}`)) THEN
        SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
        MP_TAC(ISPECL [`s:K->bool`; `y:K->real`; `v:K->real`; `w:K->real`; `t:real`;
                       `t:real`] TR_ARITH_TRANSFER_DOT_ADD_EXPAND) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
        DISCH_TAC THEN
        SUBGOAL_THEN
         `sum s (\i. (y:K->real) i * v i) + t * mu =
          (sum s (\i. y i * v i) - mu * sum s (\i. y i * z0 i)) + mu * k`
        SUBST1_TAC THENL
         [UNDISCH_TAC `sum s (\i. (y:K->real) i * z0 i) + t = k` THEN
          CONV_TAC REAL_RING;
          ASM_SIMP_TAC[INTEGER_CLOSED]];
        ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB;
          REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
        TRANS_TAC REAL_LE_TRANS `&1 * sum s (\i. (w:K->real) i * w i)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [REWRITE_TAC[GSYM REAL_POW_2] THEN ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
            GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `2` REAL_POW_ONE)] THEN
            MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
            MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE]];
          ASM_REWRITE_TAC[REAL_MUL_LID]]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `q = sum s (\i. (y:K->real) i * (z0:K->real) i)` THEN
  MP_TAC(SPEC `q:real` FLOOR) THEN STRIP_TAC THEN
  REMOVE_THEN "step" (fun th ->
    MP_TAC(SPECL [`(floor q + &1) - q`; `floor q + &1`] th) THEN
    MP_TAC(SPECL [`((floor q + &1) - q) - &1`; `(floor q + &1) - &1`] th)) THEN
  SIMP_TAC[INTEGER_CLOSED; ASSUME `integer(floor q)`;
    REAL_ARITH `b + ((f + &1) - b) - &1 = (f + &1) - &1`;
    REAL_ARITH `b + (f + &1) - b = f + &1`] THEN
  ASM_SMT_TAC[TR_ARITH_TRANSFER_INTERPOLATE]);;

let TR_ARITH_TRANSFER_PRIMITIVE = prove
 (`!s m (e:num->K->real) (L:(K->real)->bool) (y:K->real).
  FINITE s /\ (!j k. j < m /\ k < m ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\
  (!w. (!i. i IN s ==> w i = sum {k | k < m} (\k. sum s (\l. w l * e k l) * e k i)) /\ ~(sum s (\i. w i * w i) = &0) ==> ?z. z IN L /\ ~(sum s (\i. w i * z i) = &0)) /\
  (!i. i IN s ==> y i = sum {k | k < m} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ ~(sum s (\i. y i * y i) = &0)
  ==> ?w z0. (!i. i IN s ==> w i = sum {k | k < m} (\k. sum s (\l. w l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. w i * z i))) /\ sum s (\i. w i * w i) <= sum s (\i. y i * y i) /\
             z0 IN L /\ sum s (\i. w i * z0 i) = &1`,
  REPEAT GEN_TAC THEN
  TR_ARITH_TRANSFER_LABELS_TAC [""; ""; ""; ""; ""; "dual"; ""; "yint"; ""] THEN
  SUBGOAL_THEN `?n z. 0 < n /\ z IN L /\ sum s (\i. (y:K->real) i * z i) = &n`
  MP_TAC THENL
   [REMOVE_THEN "dual" (MP_TAC o SPEC `y:K->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:K->real` STRIP_ASSUME_TAC) THEN
    USE_THEN "yint" (MP_TAC o C MATCH_MP (ASSUME `(z1:K->real) IN L`)) THEN
    REWRITE_TAC[integer] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    ASM_CASES_TAC `&0 <= sum s (\i. (y:K->real) i * z1 i)` THENL
     [EXISTS_TAC `z1:K->real` THEN ASM_SMT_TAC[];
      EXISTS_TAC `\i. --((z1:K->real) i)` THEN
      REWRITE_TAC[REAL_MUL_RNEG; SUM_NEG] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `z0:K->real` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!z. z IN L ==> integer(sum s (\i. (y:K->real) i * z i) / &d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:K->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `integer(sum s (\i. (y:K->real) i * z i))` MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum s (\i. (y:K->real) i * (z i - floor(sum s (\i. y i * z i) / &d) * z0 i)) =
      sum s (\i. y i * z i) - floor(sum s (\i. y i * z i) / &d) * &d`
    MP_TAC THENL
     [SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\i. (z:K->real) i - floor(sum s (\i. (y:K->real) i * z i) / &d) * z0 i) IN L`
    MP_TAC THENL
     [MATCH_MP_TAC TR_ARITH_TRANSFER_SUBGROUP_SUB THEN
      ASM_SIMP_TAC[TR_ARITH_TRANSFER_SUBGROUP_INTEGER_MUL; FLOOR];
      ALL_TAC] THEN
    MP_TAC(SPEC `sum s (\i. (y:K->real) i * (z:K->real) i) / &d` FLOOR) THEN
    REPEAT DISCH_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    SUBGOAL_THEN `&0 < &d` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `sum s (\i. (y:K->real) i * (z:K->real) i) - floor(sum s (\i. (y:K->real) i * (z:K->real) i) / &d) * &d = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RDIV_EQ; integer; REAL_LT_LDIV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `sum s (\i. (y:K->real) i * (z:K->real) i) / &d = floor(sum s (\i. (y:K->real) i * (z:K->real) i) / &d)` SUBST1_TAC THENL
     [UNDISCH_TAC `sum s (\i. (y:K->real) i * (z:K->real) i) - floor(sum s (\i. (y:K->real) i * (z:K->real) i) / &d) * &d = &0` THEN
      UNDISCH_TAC `&0 < &d` THEN CONV_TAC REAL_FIELD;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\i. inv(&d) * (y:K->real) i` THEN EXISTS_TAC `z0:K->real` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= &d` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_SCALE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:K->real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[REAL_ARITH `(c * y) * (c * y) = (c * c) * (y * y:real)`;
                SUM_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&1 * &1` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_MUL2; REAL_LE_INV_EQ; REAL_POS; REAL_INV_LE_1];
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE]];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN ASM_SMT_TAC[REAL_MUL_LINV]]);;

let TR_ARITH_TRANSFER_LATTICE_BASIS = prove
 (`!s n (e:num->K->real) h (L:(K->real)->bool).
  FINITE s /\ &0 < h /\ (!j k. j < n /\ k < n ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\ (!z. z IN L ==> (!i. i IN s ==> z i = sum {k | k < n} (\k. sum s (\l. z l * e k l) * e k i))) /\
  (!w. (!i. i IN s ==> w i = sum {k | k < n} (\k. sum s (\l. w l * e k l) * e k i)) /\ ~(sum s (\i. w i * w i) = &0) ==> ?z. z IN L /\ ~(sum s (\i. w i * z i) = &0)) /\
  (!u. u IN L /\ ~(sum s (\i. u i * u i) = &0) ==> &4 * &n pow 2 < sum s (\i. u i * u i) * h pow 2)
  ==> ?b:num->K->real.
   (!k. k < n ==> b k IN L) /\
   (!r. (!i. i < n ==> sum {k | k < n} (\k. r k * sum s (\l. b k l * e i l)) = &0) ==> !k. k < n ==> r k = &0) /\
   (!x. x IN L ==> ?c:num->int. !i. i < n ==> sum s (\l. x l * e i l) = sum {k | k < n} (\k. real_of_int(c k) * sum s (\l. b k l * e i l))) /\
   (!c:num->int. ?x. x IN L /\ !i. i < n ==> sum s (\l. x l * e i l) = sum {k | k < n} (\k. real_of_int(c k) * sum s (\l. b k l * e i l)))`,
  REPEAT GEN_TAC THEN
  TR_ARITH_TRANSFER_LABELS_TAC [""; ""; ""; ""; ""; ""; ""; "dual"; "long"] THEN
  MP_TAC(ISPECL [`{k:num | k < n}`;
                 `\(x:K->real) (k:num). sum s (\l. x l * (e:num->K->real) k l)`;
                 `L:(K->real)->bool`]
    REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\i:K. &0` THEN ASM_REWRITE_TAC[REAL_MUL_LZERO; SUM_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      EXISTS_TAC `\i. (x:K->real) i - y i` THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_ARITH_TRANSFER_SUBGROUP_SUB THEN ASM_REWRITE_TAC[];
        SIMP_TAC[REAL_SUB_RDISTRIB; SUM_SUB; ASSUME `FINITE(s:K->bool)`]];
      EXISTS_TAC `&2 / h` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `x:K->real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `sum s (\i. (x:K->real) i * x i) = &0` ASSUME_TAC THENL
       [ASM_CASES_TAC `sum s (\i. (x:K->real) i * x i) = &0` THEN
        ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "long" (MP_TAC o SPEC `x:K->real`) THEN
        ASM_REWRITE_TAC[REAL_NOT_LT] THEN
        MP_TAC(ISPECL [`s:K->bool`; `n:num`; `e:num->K->real`; `x:K->real`;
                       `x:K->real`] TR_ARITH_TRANSFER_FRAME_DOT) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN
         `!k. sum s (\l. (e:num->K->real) k l * (x:K->real) l) =
              sum s (\l. x l * e k l)`
         (fun th -> REWRITE_TAC[th]) THENL
         [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[REAL_MUL_SYM];
          ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `sum {k:num | k < n} (\k. (&2 / h) pow 2) * h pow 2` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
          MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
          ASM_SMT_TAC[REAL_POW_2; REAL_LE_SQUARE_ABS];
          SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
          SUBGOAL_THEN `(&n * (&2 / h) pow 2) * h pow 2 = &4 * &n` SUBST1_TAC THENL
           [UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
          REWRITE_TAC[REAL_ARITH `&4 * x <= &4 * y <=> x <= y`; REAL_OF_NUM_POW; REAL_OF_NUM_LE;
            EXP_2; LE_SQUARE_REFL]];
        ALL_TAC] THEN
      ASM_SMT_TAC[SUM_EQ_0; REAL_ENTIRE; SUM_POS_EQ_0; REAL_LE_SQUARE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `b:num->K->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "coord") ASSUME_TAC)))))) THEN
  (SUBGOAL_THEN `r:num = n` SUBST_ALL_TAC) THENL
  [ASM_REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN
   DISCH_TAC THEN
   MP_TAC(ISPECL [`\k j. sum s (\l. (b:num->K->real) j l * (e:num->K->real) k l)`;
                   `{k:num | k < n}`; `{j:num | j < r}`]
      REAL_FUNCTIONS_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM; GSYM NOT_LT] THEN
   (X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> sum s (\l. (\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i)) l *
                       e j l) = c j`
  (LABEL_TAC "cj")) THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_COEFF THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   (SUBGOAL_THEN `sum s (\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i) * sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i)) = &0` ASSUME_TAC) THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    REMOVE_THEN "dual" (MP_TAC o SPEC
     `(\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i))`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`s:K->bool`; `n:num`; `e:num->K->real`; `(\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i))`]
        TR_ARITH_TRANSFER_FRAME_SPAN) THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:K->real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))] THEN
    REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:K->bool`; `{k:num | k < n}`; `c:num->real`; `e:num->K->real`;
                 `(\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i))`; `z:K->real`] TR_ARITH_TRANSFER_DOT_EXPAND) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
    USE_THEN "coord" (MP_TAC o C MATCH_MP (ASSUME `(z:K->real) IN L`)) THEN
    (DISCH_THEN(X_CHOOSE_TAC `cz:num->int`) THEN
  TRANS_TAC EQ_TRANS
   `sum {k:num | k < n}
      (\k. (c:num->real) k *
           sum {j:num | j < r}
             (\j. sum s (\l. (b:num->K->real) j l * (e:num->K->real) k l) *
                  real_of_int((cz:num->int) j)))` THEN
  CONJ_TAC) THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `sum s (\l. (z:K->real) l * (e:num->K->real) k l)` THEN
    ASM_SMT_TAC[SUM_EQ];
      REWRITE_TAC[MATCH_MP TR_ARITH_TRANSFER_SUM_SWAP_MUL
    (CONJ (SPEC `n:num` FINITE_NUMSEG_LT) (SPEC `r:num` FINITE_NUMSEG_LT))] THEN
      ASM_SMT_TAC[SUM_EQ_0]];
    ALL_TAC] THEN
   X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REMOVE_THEN "cj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(j:num) < n`))]) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `l:K` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ENTIRE] THEN DISJ1_TAC THEN
  MP_TAC(ISPECL [`\i. (\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i)) i * (\i. sum {k:num | k < n} (\k. (c:num->real) k * (e:num->K->real) k i)) i`; `s:K->bool`] SUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[REAL_LE_SQUARE] THEN
  DISCH_THEN(MP_TAC o SPEC `l:K`) THEN ASM_REWRITE_TAC[REAL_ENTIRE];
   EXISTS_TAC `b:num->K->real` THEN ASM_REWRITE_TAC[]]);;

let TR_ARITH_TRANSFER_MUL_DELTA = prove
 (`!x p. x * (if p then &1 else &0) = if p then x else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID]);;

let TR_ARITH_TRANSFER_MATRIX_INVERSE = prove
 (`!(t:num->bool) (A:num->num->real).
        FINITE t /\ ~(ring_det real_ring t A = &0)
        ==> ?C. (!i l. i IN t /\ l IN t
                       ==> sum t (\j. C i j * A j l) = if i = l then &1 else &0) /\
                ring_det real_ring t C * ring_det real_ring t A = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:num->bool`; `A:num->num->real`] REAL_MATRIX_LEFT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:num->num->real`) THEN
  EXISTS_TAC `C:num->num->real` THEN
  SUBGOAL_THEN
   `!i l. i IN t /\ l IN t
          ==> sum t (\j. (C:num->num->real) i j * A j l) =
              if i = l then &1 else &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\k:num. if k = l then &1 else &0`; `i:num`]) THEN
    ASM_REWRITE_TAC[TR_ARITH_TRANSFER_MUL_DELTA; TR_ARITH_TRANSFER_SUM_DELTA_FUN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`real_ring`; `t:num->bool`; `C:num->num->real`; `A:num->num->real`]
    RING_DET_MUL) THEN
  ASM_REWRITE_TAC[REAL_RING_CLAUSES; REAL_RING_SUM; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_det real_ring (t:num->bool) (\i j. if (i:num) = j then ring_1 real_ring else ring_0 real_ring)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[REAL_RING_CLAUSES];
    ASM_SIMP_TAC[RING_DET_I; REAL_RING_CLAUSES]]);;

let TR_ARITH_TRANSFER_SUM_SQUARE_BOUND = prove
 (`!n (a:num->real) c.
        (!k. k < n ==> abs(a k) <= c)
        ==> sum {k | k < n} (\k. a k * a k) <= &n * c pow 2`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum {k:num | k < n} (\k. (c:real) pow 2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM REAL_POW_2; GSYM REAL_LE_SQUARE_ABS] THEN
    ASM_MESON_TAC[REAL_ARITH `abs a <= c ==> abs a <= abs c`];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_LE_REFL]]);;

(* In the proof the hypotheses "span" (L lies in the frame) and "ind" (the    *)
(* b k are independent) are assumed as equations with T: as they stand the   *)
(* simplifier would take them for rewrites of every term f x.                *)

let TR_ARITH_TRANSFER_SHORT_DUAL = prove
 (`!s n (e:num->K->real) h (L:(K->real)->bool) (b:num->K->real).
  FINITE s /\ &0 < h /\ 0 < n /\ (!j k. j < n /\ k < n ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\ (!z. z IN L ==> (!i. i IN s ==> z i = sum {k | k < n} (\k. sum s (\l. z l * e k l) * e k i))) /\
  (!u. u IN L /\ ~(sum s (\i. u i * u i) = &0) ==> &4 * &n pow 2 < sum s (\i. u i * u i) * h pow 2) /\
  (!k. k < n ==> b k IN L) /\
  (!r. (!i. i < n ==> sum {k | k < n} (\k. r k * sum s (\l. b k l * e i l)) = &0) ==> !k. k < n ==> r k = &0) /\
  (!x. x IN L ==> ?c:num->int. !i. i < n ==> sum s (\l. x l * e i l) = sum {k | k < n} (\k. real_of_int(c k) * sum s (\l. b k l * e i l))) /\
  (!c:num->int. ?x. x IN L /\ !i. i < n ==> sum s (\l. x l * e i l) = sum {k | k < n} (\k. real_of_int(c k) * sum s (\l. b k l * e i l)))
  ==> ?y. (!i. i IN s ==> y i = sum {k | k < n} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ ~(sum s (\i. y i * y i) = &0) /\ sum s (\i. y i * y i) <= h pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "orth") (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span" o EQT_INTRO) (CONJUNCTS_THEN2 (LABEL_TAC "long")
   (CONJUNCTS_THEN2 (LABEL_TAC "bL") (CONJUNCTS_THEN2 (LABEL_TAC "ind" o EQT_INTRO)
   (CONJUNCTS_THEN2 (LABEL_TAC "coord") (LABEL_TAC "lat"))))))))))) THEN
  SUBGOAL_THEN
   `?A. !i j. sum s (\l. (b:num->K->real) j l * (e:num->K->real) i l) = A i j`
  (X_CHOOSE_THEN `A:num->num->real` (fun th ->
     RULE_ASSUM_TAC(PURE_REWRITE_RULE[th]) THEN LABEL_TAC "A" th)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_det real_ring {k:num | k < n} (A:num->num->real) = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`real_ring`; `{k:num | k < n}`; `A:num->num->real`]
      RING_DET_INDEPENDENT_COLUMNS) THEN
    REWRITE_TAC[FIELD_REAL_RING; FINITE_NUMSEG_LT; REAL_RING_CLAUSES; IN_UNIV;
                REAL_RING_SUM; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
    USE_THEN "ind" (MATCH_MP_TAC o EQT_ELIM) THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~({k:num | k < n} = {}) /\ &0 < sqrt(&n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT] THEN ASM_SMT_TAC[MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rho. &0 < rho /\ rho pow 2 * h pow 2 = &4 * &n /\ inv rho <= h / sqrt(&n)`
  (X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `&2 * sqrt(&n) / h` THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_ARITH `&0 < &2`] THEN CONJ_TAC THENL
     [SIMP_TAC[real_div; REAL_POW_MUL; REAL_POW_INV; SQRT_POW_2; REAL_POS] THEN
      UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
      SUBGOAL_THEN `inv(&2 * sqrt(&n) / h) = (h / sqrt(&n)) / &2` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&0 < sqrt(&n)` THEN CONV_TAC REAL_FIELD;
        MATCH_MP_TAC(REAL_ARITH `&0 <= q ==> q / &2 <= q`) THEN
        ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:real) pow n < abs(ring_det real_ring {k:num | k < n} (A:num->num->real))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{k:num | k < n}`; `A:num->num->real`; `\i:num. (rho:real)`]
      MINKOWSKI_LINEAR_FORMS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; PRODUCT_CONST; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->int` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) (LABEL_TAC "xb")))) THEN
    USE_THEN "lat" (X_CHOOSE_THEN `z:K->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "zc")) o SPEC `x:num->int`) THEN
    SUBGOAL_THEN
     `!i. i < n ==> abs(sum s (\l. (z:K->real) l * (e:num->K->real) i l)) <= rho`
    (LABEL_TAC "zb") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "zc" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < n`)]) THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN USE_THEN "xb" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sum s (\i. (z:K->real) i * z i) = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      REMOVE_THEN "long" (MP_TAC o SPEC `z:K->real`) THEN ASM_REWRITE_TAC[REAL_NOT_LT] THEN
      TRANS_TAC REAL_LE_TRANS `(&n * rho pow 2) * h pow 2` THEN CONJ_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(ISPECL [`s:K->bool`; `n:num`; `e:num->K->real`; `z:K->real`; `z:K->real`]
        TR_ARITH_TRANSFER_FRAME_DOT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "span" (MATCH_MP_TAC o EQT_ELIM) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `!k. sum s (\l. (e:num->K->real) k l * (z:K->real) l) = sum s (\l. z l * e k l)`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM;
        MATCH_MP_TAC TR_ARITH_TRANSFER_SUM_SQUARE_BOUND THEN USE_THEN "zb" ACCEPT_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `~((x:num->int) j = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
    SUBGOAL_THEN `!k. k < n ==> real_of_int((x:num->int) k) = &0`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ind" (MATCH_MP_TAC o EQT_ELIM) THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "zc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(i:num) < n`))]) THEN
    ASM_SMT_TAC[SUM_EQ_0; REAL_ENTIRE; SUM_POS_EQ_0; REAL_LE_SQUARE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{k:num | k < n}`; `A:num->num->real`] TR_ARITH_TRANSFER_MATRIX_INVERSE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num->num->real` (CONJUNCTS_THEN2 (LABEL_TAC "CA")
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`{k:num | k < n}`; `\k l. (C:num->num->real) l k`; `\k:num. h / sqrt(&n)`]
    MINKOWSKI_LINEAR_FORMS) THEN
  ASM_SIMP_TAC[RING_DET_TRANSP; FINITE_NUMSEG_LT; PRODUCT_CONST; CARD_NUMSEG_LT; IN_ELIM_THM;
    REAL_LT_DIV] THEN
  ANTS_TAC THENL
   [MAP_EVERY ABBREV_TAC
     [`dA = ring_det real_ring {k:num | k < n} (A:num->num->real)`;
      `dC = ring_det real_ring {k:num | k < n} (C:num->num->real)`] THEN
    CONJ_TAC THENL [UNDISCH_TAC `dC * dA = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `inv(rho) pow n` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `abs dC = inv(abs dA)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_LINV_UNIQ THEN
        ASM_REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_NUM];
        ASM_SIMP_TAC[REAL_POW_INV; REAL_LE_INV2; REAL_LT_IMP_LE; REAL_POW_LT]];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->int` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) (LABEL_TAC "tb")))) THEN
  SUBGOAL_THEN
   `?cc. !k. sum {l:num | l < n}
               (\l. (C:num->num->real) l k * real_of_int((t:num->int) l)) = cc k`
  (X_CHOOSE_THEN `cc:num->real` (fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN LABEL_TAC "cc" th)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m < n ==> sum {k:num | k < n} (\k. cc k * (A:num->num->real) k m) =
                  real_of_int((t:num->int) m)`
  (LABEL_TAC "ct") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "cc" (fun th -> REWRITE_TAC[GSYM th]) THEN
    TRANS_TAC EQ_TRANS
     `sum {l:num | l < n} (\l. real_of_int((t:num->int) l) *
        sum {k:num | k < n} (\k. (C:num->num->real) l k * (A:num->num->real) k m))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[TR_ARITH_TRANSFER_SUM_SWAP_MUL; FINITE_NUMSEG_LT; REAL_MUL_SYM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum {l:num | l < n}
          (\l. real_of_int((t:num->int) l) * (if l = m then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `l:num` THEN
      DISCH_TAC THEN AP_TERM_TAC THEN USE_THEN "CA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[TR_ARITH_TRANSFER_MUL_DELTA; TR_ARITH_TRANSFER_SUM_DELTA_FUN;
        IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC `y = \i:K. sum {k:num | k < n} (\k. cc k * (e:num->K->real) k i)` THEN
  SUBGOAL_THEN `!k. k < n ==> sum s (\l. (y:K->real) l * (e:num->K->real) k l) = cc k`
  (LABEL_TAC "yc") THENL
   [EXPAND_TAC "y" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_COEFF THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN L ==> integer(sum s (\i. (y:K->real) i * z i))` ASSUME_TAC THENL
   [X_GEN_TAC `z:K->real` THEN DISCH_TAC THEN
    USE_THEN "coord" (X_CHOOSE_THEN `cz:num->int` (LABEL_TAC "cz") o
      C MATCH_MP (ASSUME `(z:K->real) IN L`)) THEN
    SUBGOAL_THEN
     `sum s (\i. (y:K->real) i * z i) =
      sum {m:num | m < n}
          (\m. real_of_int((t:num->int) m) * real_of_int((cz:num->int) m))`
    SUBST1_TAC THENL
     [ALL_TAC; SIMP_TAC[INTEGER_SUM; INTEGER_CLOSED; INTEGER_REAL_OF_INT]] THEN
    MP_TAC(ISPECL [`s:K->bool`; `{k:num | k < n}`; `cc:num->real`; `e:num->K->real`;
                   `y:K->real`; `z:K->real`] TR_ARITH_TRANSFER_DOT_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXPAND_TAC "y" THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum {k:num | k < n} (\k. cc k * sum {m:num | m < n}
         (\m. (A:num->num->real) k m * real_of_int((cz:num->int) m)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      USE_THEN "cz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[TR_ARITH_TRANSFER_SUM_SWAP_MUL; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum s (\i. (y:K->real) i * y i) = sum {k:num | k < n} (\k. cc k * cc k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:K->bool`; `{k:num | k < n}`; `cc:num->real`; `e:num->K->real`;
                   `y:K->real`; `y:K->real`] TR_ARITH_TRANSFER_DOT_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXPAND_TAC "y" THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN
    DISCH_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    USE_THEN "yc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `y:K->real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:K->bool`; `n:num`; `e:num->K->real`; `y:K->real`]
      TR_ARITH_TRANSFER_FRAME_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `cc:num->real` THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~((t:num->int) j = &0)` THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN
    USE_THEN "ct" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(j:num) < n`))]) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\k:num. (cc:num->real) k * cc k`; `{k:num | k < n}`] SUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_SQUARE; IN_ELIM_THM; REAL_ENTIRE] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LZERO];
    TRANS_TAC REAL_LE_TRANS `&n * (h / sqrt(&n)) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_ARITH_TRANSFER_SUM_SQUARE_BOUND THEN USE_THEN "tb" ACCEPT_TAC;
      ALL_TAC] THEN
    SIMP_TAC[real_div; REAL_POW_MUL; REAL_POW_INV; SQRT_POW_2; REAL_POS] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `0 < n` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN CONV_TAC REAL_FIELD]);;

let TR_ARITH_TRANSFER_CORE = prove
 (`!s h. FINITE s /\ &0 < h ==> !m. (!(e:num->K->real) (L:(K->real)->bool) (u:K->real). (!j k. j < m /\ k < m ==> sum s (\i. e j i * e k i) = if j = k then &1 else &0) /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\ (!z. z IN L ==> (!i. i IN s ==> z i = sum {k | k < m} (\k. sum s (\l. z l * e k l) * e k i))) /\ (!i. i IN s ==> u i = sum {k | k < m} (\k. sum s (\l. u l * e k l) * e k i)) /\ (!y. (!i. i IN s ==> y i = sum {k | k < m} (\k. sum s (\l. y l * e k l) * e k i)) /\ (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &(m) * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * u i) - n) <= &1 / &8)) ==> ?z. z IN L /\ sum s (\i. (u i - z i) * (u i - z i)) * h pow 2 <= &(m) pow 3)`,
  GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
  [REPEAT STRIP_TAC THEN EXISTS_TAC `\i:K. &0` THEN ASM_SMT_TAC[SUM_EQ_0];
   POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  TR_ARITH_TRANSFER_LABELS_TAC [""; ""; "add"; ""; ""; ""; "test"] THEN
  ASM_CASES_TAC `?w:K->real. (!i. i IN s ==> w i = sum {k | k < SUC m} (\k. sum s (\l. w l * e k l) * e k i)) /\ ~(sum s (\i. w i * w i) = &0) /\ (!z. z IN L ==> sum s (\i. w i * z i) = &0)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:K->real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_PROJECT THEN
    MAP_EVERY EXISTS_TAC [`e:num->K->real`; `w:K->real`] THEN
    ASM_REWRITE_TAC[];
    POP_ASSUM(LABEL_TAC "noorth")] THEN
  ASM_CASES_TAC `?w:K->real. w IN (L:(K->real)->bool) /\ ~(sum s (\i. w i * w i) = &0) /\ sum s (\i. w i * w i) * h pow 2 <= &4 * &(SUC m) pow 2` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:K->real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TR_ARITH_TRANSFER_PROJECT THEN
    MAP_EVERY EXISTS_TAC [`e:num->K->real`; `w:K->real`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!w:K->real. (!i. i IN s ==> w i = sum {k | k < SUC m} (\k. sum s (\l. w l * e k l) * e k i)) /\ ~(sum s (\i. w i * w i) = &0) ==> ?z. z IN L /\ ~(sum s (\i. w i * z i) = &0))` ASSUME_TAC THENL
   [REMOVE_THEN "noorth" MP_TAC THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!w:K->real. w IN (L:(K->real)->bool) /\ ~(sum s (\i. w i * w i) = &0) ==> &4 * &(SUC m) pow 2 < sum s (\i. w i * w i) * h pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:K->bool`; `SUC m`; `e:num->K->real`; `h:real`;
                 `L:(K->real)->bool`] TR_ARITH_TRANSFER_LATTICE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->K->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:K->bool`; `SUC m`; `e:num->K->real`; `h:real`;
                 `L:(K->real)->bool`; `b:num->K->real`] TR_ARITH_TRANSFER_SHORT_DUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LT_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:K->bool`; `SUC m`; `e:num->K->real`; `L:(K->real)->bool`;
                 `y:K->real`] TR_ARITH_TRANSFER_PRIMITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:K->real` (X_CHOOSE_THEN `z0:K->real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `sum s (\i. (w:K->real) i * w i) <= h pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `h pow 2 <= &(SUC m) * h pow 2` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  USE_THEN "test" (MP_TAC o SPEC `w:K->real`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n0:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(sum s (\i. (w:K->real) i * w i) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `sum s (\i. (w:K->real) i * z0 i) = &1` THEN
    MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x = &1 ==> F`) THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `l:K` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ENTIRE] THEN DISJ1_TAC THEN
    MP_TAC(ISPECL [`\i. (w:K->real) i * w i`; `s:K->bool`] SUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[REAL_LE_SQUARE] THEN
    DISCH_THEN(MP_TAC o SPEC `l:K`) THEN ASM_REWRITE_TAC[REAL_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i IN s ==> ((u:K->real) i - n0 * (z0:K->real) i) = sum {k | k < SUC m} (\k. sum s (\l. ((u:K->real) l - n0 * (z0:K->real) l) * e k l) * e k i))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN EXISTS_TAC `\i. &1 * (u:K->real) i + --n0 *
      (z0:K->real) i` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(sum s (\i. (w:K->real) i * ((u:K->real) i - n0 * (z0:K->real) i))) <= &1 / &8` ASSUME_TAC THENL
   [SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. (!i. i IN s ==> y i = sum {k | k < SUC m} (\k. sum s (\l. y l * e k l) * e k i)) /\
         (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\
         sum s (\i. y i * y i) <= &(SUC m) * h pow 2
         ==> (?n. integer n /\
                  abs(sum s (\i. y i * ((u:K->real) i - n0 * (z0:K->real) i)) - n) <= &1 / &8))`
  (LABEL_TAC "test2") THENL
   [X_GEN_TAC `y1:K->real` THEN STRIP_TAC THEN
    USE_THEN "test" (MP_TAC o SPEC `y1:K->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k1 - n0 * sum s (\i. (y1:K->real) i * z0 i)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGER_CLOSED];
      SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
      UNDISCH_TAC `abs(sum s (\i. (y1:K->real) i * u i) - k1) <= &1 / &8` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_ARITH_TRANSFER_FRAME_HYPERPLANE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "fchar"))) THEN
  MP_TAC(ISPECL [`s:K->bool`; `m:num`; `e:num->K->real`; `f:num->K->real`;
    `h:real`; `L:(K->real)->bool`; `(\i. (u:K->real) i - n0 * (z0:K->real) i)`; `w:K->real`; `z0:K->real`]
    TR_ARITH_TRANSFER_RESTRICT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPECL
   [`f:num->K->real`; `{z | z IN L /\ sum s (\i. (w:K->real) i * z i) = &0}`;
    `(\i. ((u:K->real) i - n0 * (z0:K->real) i) -
          (sum s (\i. ((u:K->real) i - n0 * (z0:K->real) i) * (w:K->real) i) /
           sum s (\i. w i * w i)) * (w:K->real) i)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_MUL_RZERO; SUM_0];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_ADD_LDISTRIB] THEN
        SIMP_TAC[SUM_ADD; ASSUME `FINITE(s:K->bool)`] THEN
        ASM_REWRITE_TAC[REAL_ADD_RID]];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REWRITE_TAC[REAL_MUL_RNEG; SUM_NEG; REAL_NEG_0]];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:K->real` THEN STRIP_TAC THEN
      USE_THEN "fchar" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[SUM_EQ];
      USE_THEN "fchar" (MP_TAC o SPEC
       `(\i. ((u:K->real) i - n0 * (z0:K->real) i) -
             (sum s (\i. ((u:K->real) i - n0 * (z0:K->real) i) * (w:K->real) i) /
              sum s (\i. w i * w i)) * (w:K->real) i)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_EQ THEN
        EXISTS_TAC `\i. &1 * ((u:K->real) i - n0 * (z0:K->real) i) + --(sum s (\i. ((u:K->real) i -
          n0 * (z0:K->real) i) * (w:K->real) i) / sum s (\i. w i * w i)) * (w:K->real) i` THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL
         [REAL_ARITH_TAC;
          MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_LINEAR THEN ASM_REWRITE_TAC[]];
        SIMP_TAC[TR_ARITH_TRANSFER_DOT_SUB_LINEAR; ASSUME `FINITE(s:K->bool)`] THEN
        UNDISCH_TAC `~(sum s (\i. (w:K->real) i * w i) = &0)` THEN
        CONV_TAC REAL_FIELD];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
   REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `u2:K->real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
   REWRITE_TAC[IN_ELIM_THM] THEN
   STRIP_TAC THEN
   EXISTS_TAC `\i. n0 * (z0:K->real) i + (u2:K->real) i` THEN
   CONJ_TAC THENL
   [USE_THEN "add" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_ARITH_TRANSFER_SUBGROUP_INTEGER_MUL];
    ALL_TAC] THEN
   REWRITE_TAC[] THEN
   SUBGOAL_THEN
   `sum s (\i. ((u:K->real) i - (n0 * (z0:K->real) i + (u2:K->real) i)) *
               (u i - (n0 * z0 i + u2 i))) =
    sum s (\i. ((u:K->real) i - n0 * (z0:K->real) i - (u2:K->real) i) * ((u:K->real) i - n0 * (z0:K->real) i - (u2:K->real) i))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
   MATCH_MP_TAC TR_ARITH_TRANSFER_COMBINE THEN EXISTS_TAC `w:K->real` THEN
   MP_TAC(ISPECL [`s:K->bool`; `w:K->real`; `(\i. (u:K->real) i - n0 * (z0:K->real) i)`; `u2:K->real`; `&0`; `(\i. ((u:K->real) i - n0 * (z0:K->real) i) - (u2:K->real) i)`]
    TR_ARITH_TRANSFER_PROJ_SHIFT) THEN
   REWRITE_TAC[] THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `sum s (\i. (u2:K->real) i * (w:K->real) i) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
   ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
   REWRITE_TAC[GSYM real_div] THEN
   CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
   TRANS_TAC REAL_LE_TRANS `sum s (\i. (w:K->real) i * w i)` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC TR_ARITH_TRANSFER_RESIDUE_REAL THEN
    EXISTS_TAC `&(SUC m)` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE];
      X_GEN_TAC `c:real` THEN STRIP_TAC THEN
      USE_THEN "test2" (MP_TAC o SPEC `\i. c * (w:K->real) i`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC TR_ARITH_TRANSFER_FRAME_SCALE THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `z:K->real` THEN DISCH_TAC THEN
          REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
          ASM_SMT_TAC[INTEGER_CLOSED];
          REWRITE_TAC[REAL_ARITH `(c * w) * (c * w) = c pow 2 * (w * w:real)`;
                      SUM_LMUL] THEN
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL]]];
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
      MATCH_MP_TAC(GEN_ALL SUM_POS_LE) THEN REWRITE_TAC[REAL_LE_SQUARE]]]]);;

let TR_ARITH_TRANSFER_INDEX_FRAME = prove
 (`!s n (g:num->K).
  FINITE s /\ (!k. k < n ==> g k IN s) /\ (!i. i IN s ==> ?!k. k < n /\ g k = i)
  ==> (!j k. j < n /\ k < n ==> sum s (\i. (\k i. if i = (g:num->K) k then &1 else &0) j i * (\k i. if i = (g:num->K) k then &1 else &0) k i) = if j = k then &1 else &0) /\
      !v:K->real. (!i. i IN s ==> v i = sum {k | k < n} (\k. sum s (\l. v l * (\k i. if i = (g:num->K) k then &1 else &0) k l) * (\k i. if i = (g:num->K) k then &1 else &0) k i))`,
  REPEAT GEN_TAC THEN TR_ARITH_TRANSFER_LABELS_TAC [""; ""; "uniq"] THEN
  SUBGOAL_THEN `!j k. j < n /\ k < n /\ (g:num->K) j = g k ==> j = k` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f k. k < n ==> sum s (\l. (f:K->real) l * (if l = (g:num->K) k then &1 else &0)) = f(g k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_ARITH_TRANSFER_MUL_DELTA; TR_ARITH_TRANSFER_SUM_DELTA_FUN];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\i:K. if i = (g:num->K) j then &1 else &0`; `k:num`]) THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `v:K->real` THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum {k:num | k < n} (\k. (v:K->real)((g:num->K) k) *
                               (if i = g k then &1 else &0))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[SUM_EQ]] THEN
    REMOVE_THEN "uniq" (MP_TAC o SPEC `i:K`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `k0:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    TRANS_TAC EQ_TRANS
     `sum {k:num | k < n} (\k. if k = k0 then (v:K->real) i else &0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[TR_ARITH_TRANSFER_SUM_DELTA_FUN; IN_ELIM_THM];
      MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[]]]);;

let TR_ARITH_TRANSFER_FULL_CORE = prove
 (`!s n (g:num->K) h (L:(K->real)->bool) (u:K->real).
  FINITE s /\ (!k. k < n ==> g k IN s) /\ (!i. i IN s ==> ?!k. k < n /\ g k = i) /\
  &0 < h /\ ((\i. &0) IN L /\ (!y z. y IN L /\ z IN L ==> (\i. y i + z i) IN L) /\ (!y. y IN L ==> (\i. --(y i)) IN L)) /\
  (!y. (!z. z IN L ==> integer(sum s (\i. y i * z i))) /\ sum s (\i. y i * y i) <= &n * h pow 2 ==> (?n. integer n /\ abs(sum s (\i. y i * u i) - n) <= &1 / &8))
  ==> ?z. z IN L /\ sum s (\i. (u i - z i) * (u i - z i)) * h pow 2 <= &n pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_TRANSFER_INDEX_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `n:num` (MP (SPEC_ALL TR_ARITH_TRANSFER_CORE)
    (CONJ (ASSUME `FINITE(s:K->bool)`) (ASSUME `&0 < h`)))) THEN
  DISCH_THEN(MP_TAC o SPECL [`(\k i. if i = (g:num->K) k then &1 else &0)`; `L:(K->real)->bool`; `u:K->real`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TR_ARITH_TRANSFER_FINAL_REAL = prove
 (`!a S H n.
        &0 < H /\ &0 < n /\ &0 <= a /\ a <= S /\
        S * (H / sqrt n) pow 2 <= n pow 3
        ==> a <= (n pow 2 / H) pow 2`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `S:real` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `S * (H / sqrt n) pow 2 <= n pow 3` THEN
  ASM_SIMP_TAC[real_div; REAL_POW_MUL; REAL_POW_INV; SQRT_POW_2;
               REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_POW_LT] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> a <= x ==> a <= y`) THEN
  UNDISCH_TAC `&0 < H` THEN UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD);;

let TR_ARITH_TRANSFER_COORD_BOUND = prove
 (`!(s:K->bool) (y:K->real) i b.
        FINITE s /\ i IN s /\ &0 <= b /\ sum s (\i. y i * y i) <= b pow 2
        ==> abs(y i) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{i:K}`; `s:K->bool`; `\i. (y:K->real) i * y i`]
    SUM_SUBSET_SIMPLE) THEN
  ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; REAL_LE_SQUARE] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `abs a <= abs b /\ &0 <= b ==> abs a <= b`) THEN
  ASM_SMT_TAC[REAL_LE_SQUARE_ABS]);;

let TR_ARITH_TRANSFER_SQRT_SCALE = prove
 (`!n H. &0 < n ==> n * (H / sqrt n) pow 2 = H pow 2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  UNDISCH_TAC `&0 < n` THEN CONV_TAC REAL_FIELD);;

let TR_ARITH_TRANSFER_LAWS_REAL = prove
 (`!(s:B->bool) (G:(B->real)->bool) (x:B->real) H.
        FINITE s /\
        (\i. &0) IN G /\
        (!y z. y IN G /\ z IN G ==> (\i. y i + z i) IN G) /\
        (!y. y IN G ==> (\i. --(y i)) IN G) /\
        &0 < H /\
        (!y. (!i. i IN s ==> abs(y i) <= H) /\
             (!z. z IN G ==> integer(sum s (\i. y i * z i)))
             ==> ?n. integer n /\ abs(sum s (\i. y i * x i) - n) <= &1 / &8)
        ==> ?z. z IN G /\
                !i. i IN s ==> abs(z i - x i) <= &(CARD s) pow 2 / H`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `s:B->bool = {}` THENL
   [EXISTS_TAC `\i:B. &0` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B->bool`; `CARD(s:B->bool)`] HAS_SIZE_INDEX) THEN
  ASM_SIMP_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:B->bool`; `CARD(s:B->bool)`; `g:num->B`;
                 `H / sqrt(&(CARD(s:B->bool)))`; `G:(B->real)->bool`;
                 `x:B->real`] TR_ARITH_TRANSFER_FULL_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_DIV; SQRT_POS_LT];
      ALL_TAC] THEN
    X_GEN_TAC `y:B->real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[TR_ARITH_TRANSFER_COORD_BOUND;
      TR_ARITH_TRANSFER_SQRT_SCALE];
    DISCH_THEN(X_CHOOSE_THEN `z:B->real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `z:B->real` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ABS_SUB] THEN
  MP_TAC(ISPECL [`s:B->bool`; `\i. (x:B->real) i - (z:B->real) i`; `i:B`;
                 `&(CARD(s:B->bool)) pow 2 / H`] TR_ARITH_TRANSFER_COORD_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE; TR_ARITH_TRANSFER_FINAL_REAL]);;
