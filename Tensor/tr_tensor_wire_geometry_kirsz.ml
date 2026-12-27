(* ========================================================================= *)
(* Kirszbraun extension with auxiliary constraints, from CAT(0) comparison.  *)
(* To add one point, let its majorizing Euclidean position vary: the         *)
(* feasible positions form a closed set, and for an active constraint the    *)
(* position can move towards that site (a geodesic in the metric and the     *)
(* comparison inequality). At a feasible position closest to a target the    *)
(* squared distances to the active sites have nonnegative derivative towards *)
(* the target, so the position is the target. Iterating over the points      *)
(* gives the extension (TR_TENSOR_WIRE_GEOMETRY_EXTEND), and with the plane  *)
(* result TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE of                            *)
(* Tensor/tr_tensor_wire_geometry_comparison.ml the two metric results       *)
(* (TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP).                   *)
(*                                                                           *)
(*   tr_tensor_wire_geometry_feasible holds i s d p w x e                    *)
(*                    the pair (x,e) is feasible: e extends d to w INSERT s  *)
(*                    with the constraint, and the position x majorizes the  *)
(*                    distances from w                                       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_wire_geometry_defs.ml and       *)
(* Tensor/tr_tensor_wire_geometry_comparison.ml).                            *)
(* - The sites are finite nonempty site sets s, t of one site type I; a      *)
(*   distance with one more point is a distance on w INSERT s for a site w   *)
(*   outside s, and that it extends d is agreement with d on s. Families     *)
(*   and constraints are good:(I->bool)->(I->I->real)->bool and              *)
(*   holds:(A->I)->(I->bool)->(I->I->real)->bool with the predicates         *)
(*   tr_tensor_wire_geometry_family and tr_tensor_wire_geometry_constraint;  *)
(*   that the constraint holds for d is holds i s d with the marking i into  *)
(*   s.                                                                      *)
(* - The Euclidean space is real^N (the results are used at the plane        *)
(*   real^2); the position moved from x towards y is                         *)
(*   (&1 - t) % x + t % y.                                                   *)
(* - TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_MOVE, TR_TENSOR_WIRE_GEOMETRY_INSERT   *)
(*   and TR_TENSOR_WIRE_GEOMETRY_EXTEND assume INFINITE(:I): moving the      *)
(*   added point inserts a fresh site, and the comparison inequality         *)
(*   TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT of                                   *)
(*   Tensor/tr_tensor_wire_geometry_comparison.ml assumes it; the two metric *)
(*   results assume it too.                                                  *)
(* - Compactness of the feasible pairs within a ball is used only to attain  *)
(*   the minimum of the distance to a target; it is stated in that form      *)
(*   (TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_COMPACT: some feasible pair           *)
(*   minimizes the distance to the target).                                  *)
(* - TR_TENSOR_WIRE_GEOMETRY_DIST_MOVE holds for all real t.                 *)
(* - TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP: no proposition    *)
(*   names the metric results; the theorem states the conjunction of the     *)
(*   two (encoding: Tensor/tr_tensor_wire_geometry_defs.ml), polymorphic in  *)
(*   the marking type A and the site type I. The theorems that use a metric  *)
(*   result do not have it as a hypothesis: the proof cites this theorem     *)
(*   (CONJUNCT1, CONJUNCT2).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
needs "Tensor/tr_tensor_wire_geometry_comparison.ml";;
needs "Tensor/tr_tensor_wire_geometry_realize.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two Euclidean identities.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_DIST_MOVE = prove
 (`!(x:real^N) y z t.
        dist((&1 - t) % x + t % y,z) pow 2 =
        (&1 - t) * dist(x,z) pow 2 + t * dist(y,z) pow 2 -
        t * (&1 - t) * dist(x,y) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist; NORM_POW_2; DOT_RSUB; DOT_RADD;
    DOT_RMUL; DOT_SYM] THEN CONV_TAC REAL_RING);;

let TR_TENSOR_WIRE_GEOMETRY_MIN_FLIP = prove
 (`!(x:real^N) y z t.
        (!r. &0 <= r /\ r <= &1 ==> dist(x,z) <= dist((&1 - r) % x + r % y,z)) /\
        &0 <= t
        ==> dist(x,y) <= dist((&1 - t) % x + t % z,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. &0 < r /\ r <= &1
        ==> (&1 - r) * dist(x:real^N,y) pow 2 <=
            dist(y,z) pow 2 - dist(x,z) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `dist(x:real^N,z) pow 2 <= dist((&1 - r) % x + r % y,z) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[DIST_POS_LE]; ALL_TAC] THEN
    REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_DIST_MOVE] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:real`] REAL_LE_LCANCEL_IMP) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dist(x:real^N,y) pow 2 <= dist(y,z) pow 2 - dist(x,z) pow 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_GLUE_LIMIT_LEMMA; REAL_LE_POW_2]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[DIST_POS_LE; ARITH_EQ; TR_TENSOR_WIRE_GEOMETRY_DIST_MOVE] THEN
  SUBGOAL_THEN `dist(z:real^N,y) = dist(y,z)` SUBST1_TAC THENL
   [REWRITE_TAC[DIST_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:real`; `(dist(y:real^N,z) pow 2 - dist(x,z) pow 2) -
                            dist(x,y) pow 2`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`t * t:real`; `dist(x:real^N,z) pow 2`] REAL_LE_MUL) THEN
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_LE_SQUARE]);;

(* ------------------------------------------------------------------------- *)
(* Inserting one point.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_feasible = new_definition
 `tr_tensor_wire_geometry_feasible
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) (i:A->I) (s:I->bool)
    (d:I->I->real) (p:I->real^N) (w:I) (x:real^N) (e:I->I->real) <=>
    holds i (w INSERT s) e /\
    (!a b. a IN s /\ b IN s ==> e a b = d a b) /\
    (!a. a IN s ==> e w a <= dist(x,p a))`;;

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_PSEUDO_LEMMA = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d.
        tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\
        FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ holds i s d
        ==> tr_tensor_wire_geometry_is_pseudo s d`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_family; tr_tensor_wire_geometry_constraint;
    tr_tensor_wire_geometry_wire_laws]);;

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_FRESH_LEMMA = prove
 (`!s:I->bool. INFINITE(:I) /\ FINITE s ==> ?z. ~(z IN s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:I)`; `s:I->bool`] INFINITE_DIFF_FINITE) THEN
  ASM_SMT_TAC[INFINITE_NONEMPTY]);;

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_SUBSEQ_LEMMA = prove
 (`!(s:I->bool).
        FINITE s
        ==> !(f:num->I->real) B.
              (!n a. a IN s ==> abs(f n a) <= B)
              ==> ?r g. (!m n. m < n ==> r m < r n) /\
                        (!a. a IN s ==> ((\n. f (r n) a) ---> g a) sequentially)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `\n:num. n` THEN
    EXISTS_TAC `\a:I. &0` THEN REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`f:num->I->real`; `B:real`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:num->num` (X_CHOOSE_THEN `g1:I->real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`lift(--B)`; `lift B`] COMPACT_INTERVAL) THEN
  REWRITE_TAC[compact] THEN
  DISCH_THEN(MP_TAC o SPEC `\n. lift((f:num->I->real) ((r1:num->num) n) a)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; GSYM REAL_ABS_BOUNDS] THEN
    ASM_MESON_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real^1` (X_CHOOSE_THEN `r2:num->num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(r1:num->num) o (r2:num->num)` THEN
  EXISTS_TAC `\b. if b = a then drop l else (g1:I->real) b` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  X_GEN_TAC `b:I` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[LIM_SEQUENTIALLY; REALLIM_SEQUENTIALLY; o_THM; LIFT_DROP; DIST_LIFT];
    ASM_CASES_TAC `b:I = a` THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:I`) THEN ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY;
      o_THM] THEN
    ASM_SMT_TAC[MONOTONE_BIGGER]]);;

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_LIM_DIST_LEMMA = prove
 (`!(y:num->real^N) x q.
        (y --> x) sequentially
        ==> ((\n. dist(y n,q)) ---> dist(x,q)) sequentially`,
  ASM_SIMP_TAC[TENDSTO_REAL; o_DEF; dist; LIM_NORM; LIM_SUB; LIM_CONST]);;

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_INV_LEMMA = prove
 (`!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_ARCH_INV]) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_SMT_TAC[REAL_LE_INV2]);;

let TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_COMPACT = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d (p:I->real^N) w z
    x0 e0.
        tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\
        FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ ~(w IN s) /\
        tr_tensor_wire_geometry_feasible holds i s d p w x0 e0
        ==> ?x e. tr_tensor_wire_geometry_feasible holds i s d p w x e /\
                  !y e'. tr_tensor_wire_geometry_feasible holds i s d p w y e'
                         ==> dist(x,z) <= dist(y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `F0 = tr_tensor_wire_geometry_feasible
                     (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d
                     (p:I->real^N) w` THEN
  ABBREV_TAC
   `m = inf {dist(y:real^N,z) | ?e'. (F0:real^N->(I->I->real)->bool) y e'}` THEN
  MP_TAC(ISPEC `{dist(y:real^N,z) | ?e'. (F0:real^N->(I->I->real)->bool) y e'}`
    INF) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; EXISTS_TAC `&0` THEN MESON_TAC[DIST_POS_LE]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lb") (LABEL_TAC "glb")) THEN
  SUBGOAL_THEN
   `!n. ?y e'. (F0:real^N->(I->I->real)->bool) y e' /\
               dist(y,z) < m + inv(&n + &1)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV]; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `yy:num->real^N` (X_CHOOSE_THEN `ee:num->I->I->real`
    (LABEL_TAC "seq"))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_constraint]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "closed")
    (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!n. (holds:(A->I)->(I->bool)->(I->I->real)->bool) (i:A->I)
          ((w:I) INSERT s) ((ee:num->I->I->real) n) /\
        (!a b. a IN s /\ b IN s ==> ee n a b = (d:I->I->real) a b) /\
        (!a. a IN s ==> ee n w a <= dist((yy:num->real^N) n,(p:I->real^N) a)) /\
        dist(yy n,z) < m + inv(&n + &1)`
  (LABEL_TAC "s2") THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_feasible]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. tr_tensor_wire_geometry_is_pseudo ((w:I) INSERT s)
          ((ee:num->I->I->real) n)`
  (LABEL_TAC "ps") THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_KIRSZ_PSEUDO_LEMMA; FINITE_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. inv(&n + &1) <= &1` (LABEL_TAC "inv1") THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INV_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\a:I. dist(z:real^N,(p:I->real^N) a)`;
                 `sum s (\a:I. dist(z:real^N,(p:I->real^N) a))`; `s:I->bool`]
    SUM_POS_BOUND) THEN
  ASM_SIMP_TAC[DIST_POS_LE; REAL_LE_REFL] THEN DISCH_THEN(LABEL_TAC "sumb") THEN
  ABBREV_TAC `B = m + &1 + sum s (\a:I. dist(z:real^N,(p:I->real^N) a))` THEN
  SUBGOAL_THEN
   `!n a. a IN s ==> abs((ee:num->I->I->real) n w a) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (ee:num->I->I->real) n w a` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `dist((yy:num->real^N) n,(p:I->real^N) a)` THEN
    MP_TAC(ISPECL [`(yy:num->real^N) n`; `z:real^N`; `(p:I->real^N) a`]
      DIST_TRIANGLE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`z:real^N`; `m + &1`] COMPACT_CBALL) THEN
  REWRITE_TAC[compact] THEN DISCH_THEN(MP_TAC o SPEC `yy:num->real^N`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_CBALL; DIST_SYM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^N` (X_CHOOSE_THEN `r0:num->num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_KIRSZ_SUBSEQ_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`\n a. (ee:num->I->I->real) ((r0:num->num) n) w a`;
                             `B:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:num->num` (X_CHOOSE_THEN `g:I->real`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `r = (r0:num->num) o (r1:num->num)` THEN
  SUBGOAL_THEN `!m n. m < n ==> (r:num->num) m < r n` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `((yy:num->real^N) o (r:num->num) --> x) sequentially`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[o_ASSOC; LIM_SUBSEQUENCE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN s ==> ((\n. (ee:num->I->I->real) ((r:num->num) n) w a) --->
                    (g:I->real) a) sequentially`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  EXISTS_TAC `x:real^N` THEN
  EXISTS_TAC `\u v. if u = w /\ v = w then &0
                    else if u = w then (g:I->real) v
                    else if v = w then g u else (d:I->I->real) u v` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "F0" THEN REWRITE_TAC[tr_tensor_wire_geometry_feasible] THEN
    SUBGOAL_THEN `!b. (b:I) IN s ==> ~(b = w)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "closed" MATCH_MP_TAC THEN
      EXISTS_TAC `\n. (ee:num->I->I->real) ((r:num->num) n)` THEN
      ASM_SIMP_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT] THEN
      SUBGOAL_THEN
       `(!n. (ee:num->I->I->real) n w w = &0) /\
        (!n u. u IN s ==> ee n u w = ee n w u)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN REPEAT STRIP_TAC THEN
        USE_THEN "ps" (MP_TAC o SPEC `n:num`) THEN
        ASM_SMT_TAC[tr_tensor_wire_geometry_is_pseudo];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REALLIM_CONST];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `a:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
      MAP_EVERY EXISTS_TAC
       [`\n. (ee:num->I->I->real) ((r:num->num) n) w a`;
        `\n. dist((yy:num->real^N) ((r:num->num) n),(p:I->real^N) a)`] THEN
      ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`(yy:num->real^N) o (r:num->num)`; `x:real^N`;
                       `(p:I->real^N) a`] TR_TENSOR_WIRE_GEOMETRY_KIRSZ_LIM_DIST_LEMMA) THEN
        ASM_REWRITE_TAC[o_THM];
        MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `m:real` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(yy:num->real^N) o (r:num->num)`; `x:real^N`; `z:real^N`]
    TR_TENSOR_WIRE_GEOMETRY_KIRSZ_LIM_DIST_LEMMA) THEN
  ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY; o_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(dist(x:real^N,z) - m) / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF; REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "L1")) THEN
  MP_TAC(ISPEC `(dist(x:real^N,z) - m) / &2`
    TR_TENSOR_WIRE_GEOMETRY_KIRSZ_INV_LEMMA) THEN
  ASM_REWRITE_TAC[REAL_HALF; REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "L2")) THEN
  MP_TAC(SPEC_ALL MONOTONE_BIGGER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `N1 + N2:num`) THEN ASM_SMT_TAC[]);;

let TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_MOVE = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d (p:I->real^N) w x e
    a t.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\
        FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ ~(w IN s) /\
        (!a b. a IN s /\ b IN s ==> d a b <= dist(p a,p b)) /\
        tr_tensor_wire_geometry_feasible holds i s d p w x e /\
        a IN s /\ e w a = dist(x,p a) /\ &0 <= t /\ t <= &1
        ==> ?e'. tr_tensor_wire_geometry_feasible holds i s d p w
                   ((&1 - t) % x + t % p a) e'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_feasible] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `(w:I) INSERT s` TR_TENSOR_WIRE_GEOMETRY_KIRSZ_FRESH_LEMMA) THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN DISCH_THEN(X_CHOOSE_TAC `z:I`) THEN
  SUBGOAL_THEN `!c. ~((i:A->I) c = w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_constraint]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "pull") (CONJUNCTS_THEN2 (LABEL_TAC "good")
       (LABEL_TAC "ins"))))) THEN
  REMOVE_THEN "ins" (MP_TAC o SPECL
   [`i:A->I`; `(w:I) INSERT s`; `e:I->I->real`; `w:I`; `a:I`; `t:real`]) THEN
  ASM_SIMP_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT] THEN
  DISCH_THEN(MP_TAC o SPEC `z:I`) THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':I->I->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tr_tensor_wire_geometry_distance_pull (d':I->I->real)
                (\u. if u = w then z else u)` THEN
  SUBGOAL_THEN `!b. (b:I) IN s ==> ~(b = w)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pull" MATCH_MP_TAC THEN
    EXISTS_TAC `(z:I) INSERT w INSERT s` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      SUBGOAL_THEN `(\u. if u = w then z else u) o (i:A->I) = i`
        (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]];
    ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull];
    ALL_TAC] THEN
  X_GEN_TAC `b:I` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull] THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo ((w:I) INSERT s) e`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_KIRSZ_PSEUDO_LEMMA; FINITE_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`;
                 `(z:I) INSERT w INSERT s`; `d':I->I->real`; `w:I`; `a:I`;
                 `z:I`; `t:real`; `b:I`] TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[DIST_POS_LE; ARITH_EQ] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&1 - t) * (e:I->I->real) w b pow 2 + t * (d:I->I->real) a b pow 2 -
    t * (&1 - t) * dist(x:real^N,p a) pow 2` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_DIST_MOVE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= x' /\ y <= y' ==> x + y - z <= x' + y' - z`) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG]);;

let TR_TENSOR_WIRE_GEOMETRY_INSERT = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d (p:I->real^N) w z.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\
        FINITE s /\ ~(s = {}) /\ (!c. i c IN s) /\ ~(w IN s) /\
        holds i s d /\
        (!a b. a IN s /\ b IN s ==> d a b <= dist(p a,p b))
        ==> ?e. tr_tensor_wire_geometry_feasible holds i s d p w z e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `a0:I` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `!c. ~((i:A->I) c = w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. (b:I) IN s ==> ~(b = w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`;
                 `holds:(A->I)->(I->bool)->(I->I->real)->bool`; `i:A->I`;
                 `s:I->bool`; `d:I->I->real`; `p:I->real^N`; `w:I`; `z:real^N`;
                 `(p:I->real^N) a0`;
                 `tr_tensor_wire_geometry_distance_pull (d:I->I->real)
                    (\u. if u = w then a0 else u)`]
    TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_wire_geometry_feasible] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [tr_tensor_wire_geometry_constraint]) THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s:I->bool` THEN
      ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[];
        SUBGOAL_THEN `(\u. if u = w then a0 else u) o (i:A->I) = i`
          (fun th -> ASM_REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]];
      ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull];
      ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^N` (X_CHOOSE_THEN `e:I->I->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min")))) THEN
  EXISTS_TAC `e:I->I->real` THEN
  SUBGOAL_THEN `x:real^N = z` (fun th -> ASM_SMT_TAC[th]) THEN
  ABBREV_TAC `D = dist(x:real^N,z)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_tensor_wire_geometry_feasible]) THEN
  ABBREV_TAC
   `t = inf (&1 INSERT
             IMAGE (\a. (dist(x:real^N,(p:I->real^N) a) - (e:I->I->real) w a) /
                        (D + &1))
                   {a | a IN s /\ e w a < dist(x,p a)})` THEN
  SUBGOAL_THEN `&0 <= D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[DIST_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPEC
   `&1 INSERT
    IMAGE (\a. (dist(x:real^N,(p:I->real^N) a) - (e:I->I->real) w a) / (D + &1))
          {a | a IN s /\ e w a < dist(x,p a)}` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_RESTRICT; NOT_INSERT_EMPTY;
    FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_wire_geometry_feasible
      (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s d (p:I->real^N) w
      ((&1 - t) % x + t % z) e`
  (LABEL_TAC "mv") THENL
   [ASM_REWRITE_TAC[tr_tensor_wire_geometry_feasible] THEN
    X_GEN_TAC `a:I` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(e:I->I->real) w a < dist(x:real^N,(p:I->real^N) a)` THENL
     [TRANS_TAC REAL_LE_TRANS `dist(x:real^N,(p:I->real^N) a) - t * D` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RDIV_EQ];
        EXPAND_TAC "D" THEN
        MP_TAC(ISPECL [`x:real^N`; `(&1 - t) % x + t % (z:real^N)`;
                       `(p:I->real^N) a`] DIST_TRIANGLE) THEN
        SUBGOAL_THEN `dist(x:real^N,(&1 - t) % x + t % z) = t * dist(x,z)`
        SUBST1_TAC THENL
         [REWRITE_TAC[dist; VECTOR_ARITH
            `x - ((&1 - t) % x + t % z):real^N = t % (x - z)`; NORM_MUL] THEN
          ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`];
          REAL_ARITH_TAC]];
      ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_MIN_FLIP;
                  TR_TENSOR_WIRE_GEOMETRY_FEASIBLE_MOVE]];
    ALL_TAC] THEN
  USE_THEN "mv" (fun th -> USE_THEN "min" (fun m -> MP_TAC(MATCH_MP m th))) THEN
  REWRITE_TAC[dist; VECTOR_ARITH
   `((&1 - t) % x + t % z) - z:real^N = (&1 - t) % (x - z)`; NORM_MUL] THEN
  REWRITE_TAC[GSYM dist; ASSUME `dist(x:real^N,z) = D`] THEN
  ASM_SIMP_TAC[REAL_ARITH `t <= &1 ==> abs(&1 - t) = &1 - t`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t * D = &0` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ASM_SMT_TAC[REAL_ENTIRE; DIST_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* Extension, and the metric results.                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_KIRSZ_EXTEND_SET_LEMMA = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) (p:I->real^N) t.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\ FINITE t
        ==> !n S j d0.
              CARD (t DIFF S) = n /\ S SUBSET t /\ ~(S = {}) /\
              (!a. j a IN S) /\ holds j S d0 /\
              (!x y. x IN S /\ y IN S ==> d0 x y <= dist(p x,p y))
              ==> ?e. holds j t e /\
                      (!x y. x IN S /\ y IN S ==> e x y = d0 x y) /\
                      (!x y. x IN t /\ y IN t ==> e x y <= dist(p x,p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `S:I->bool = t` SUBST_ALL_TAC THENL
     [MP_TAC(ISPEC `(t:I->bool) DIFF S` CARD_EQ_0) THEN
      ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[];
      EXISTS_TAC `d0:I->I->real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?y:I. y IN t /\ ~(y IN S)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`;
                 `holds:(A->I)->(I->bool)->(I->I->real)->bool`; `j:A->I`;
                 `S:I->bool`; `d0:I->I->real`; `p:I->real^N`; `y:I`;
                 `(p:I->real^N) y`] TR_TENSOR_WIRE_GEOMETRY_INSERT) THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_feasible; FINITE_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:I->I->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo ((y:I) INSERT S) e1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_KIRSZ_PSEUDO_LEMMA; FINITE_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(y:I) INSERT S`; `j:A->I`; `e1:I->I->real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_INSERT; NOT_INSERT_EMPTY; INSERT_SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(t:I->bool) DIFF (y INSERT S) = (t DIFF S) DELETE y`
        SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_DELETE; FINITE_DIFF; IN_DIFF] THEN ARITH_TAC;
      ASM_SMT_TAC[tr_tensor_wire_geometry_is_pseudo; DIST_REFL; DIST_SYM]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_WIRE_GEOMETRY_EXTEND = prove
 (`!(good:(I->bool)->(I->I->real)->bool)
    (holds:(A->I)->(I->bool)->(I->I->real)->bool) i s t d f (p:I->real^N).
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_constraint good holds /\
        FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
        (!a. i a IN s) /\ holds i s d /\
        (!x. x IN s ==> f x IN t) /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        (!x y. x IN s /\ y IN s ==> d x y <= dist(p (f x),p (f y)))
        ==> ?e. holds (f o i) t e /\
                (!x y. x IN s /\ y IN s ==> e (f x) (f y) = d x y) /\
                (!x y. x IN t /\ y IN t ==> e x y <= dist(p x,p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:I->I` o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_KIRSZ_EXTEND_SET_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CARD((t:I->bool) DIFF IMAGE (f:I->I) s)`; `IMAGE (f:I->I) s`;
    `(f:I->I) o (i:A->I)`;
    `tr_tensor_wire_geometry_distance_pull (d:I->I->real) (g:I->I)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; o_THM] THEN REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [tr_tensor_wire_geometry_constraint]) THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s:I->bool` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; o_THM] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[FORALL_IN_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:I->I) o (f:I->I) o (i:A->I) = i`
        (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[FUN_EQ_THM; o_THM];
      ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
        tr_tensor_wire_geometry_distance_pull]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[FUN_IN_IMAGE;
    tr_tensor_wire_geometry_distance_pull]);;

let TR_TENSOR_WIRE_GEOMETRY_METRIC_RESULTS_ASSEMBLY_STEP = prove
 (`(!good holds s t d i f p c.
            INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
            tr_tensor_wire_geometry_constraint good
              (holds:(A->I)->(I->bool)->(I->I->real)->bool) /\
            FINITE s /\ ~(s = {}) /\ FINITE t /\ ~(t = {}) /\
            (!a. i a IN s) /\ holds i s d /\
            (!x. x IN s ==> f x IN t) /\
            (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
            &0 <= c /\
            (!x y. x IN s /\ y IN s
                   ==> d x y <= c * dist(p (f x):real^2,p (f y)))
            ==> ?d'. holds (f o i) t d' /\
                     (!x y. x IN s /\ y IN s ==> d' (f x) (f y) = d x y) /\
                     (!x y. x IN t /\ y IN t
                            ==> d' x y <= c * dist(p x,p y))) /\
        (!good s d t p.
            INFINITE(:I) /\
            tr_tensor_wire_geometry_family
              (good:(I->bool)->(I->I->real)->bool) /\
            FINITE s /\ ~(s = {}) /\ good s d /\
            tr_tensor_wire_geometry_non_tree s d /\
            FINITE t /\ ~(t = {})
            ==> good t (\x y. dist(p x:real^2,p y)))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`;
                   `holds:(A->I)->(I->bool)->(I->I->real)->bool`; `i:A->I`;
                   `s:I->bool`; `t:I->bool`; `d:I->I->real`; `f:I->I`;
                   `\x. c % (p:I->real^2) x`] TR_TENSOR_WIRE_GEOMETRY_EXTEND) THEN
    ASM_REWRITE_TAC[DIST_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= c ==> abs c = c`];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE]]);;
