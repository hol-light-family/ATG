(* ========================================================================= *)
(* Dominated extension of linear functionals on spaces of real functions     *)
(* (the M. Riesz extension step). The tree has no Hahn-Banach theorem; this  *)
(* file proves the real one-dimensional extension step and closes it under   *)
(* Zorn's lemma (ZL_SUBSETS_UNIONS_NONEMPTY, Library/wo.ml).                 *)
(*                                                                           *)
(* Setting. A real vector space is a set V:(A->real)->bool of real           *)
(* functions closed under pointwise sums and pointwise scalar multiples (no  *)
(* other structure on A is used).                                            *)
(*  - lib_riesz_graph V p G: G is the graph of a linear functional on a      *)
(*    linear subspace of V (a set of pairs (x,r) closed under sums and       *)
(*    scalar multiples, single-valued) dominated by p (r <= p x).            *)
(*  - LIB_RIESZ_GRAPH_EXTEND: a nonempty dominated graph whose domain misses *)
(*    some z in V extends to a dominated graph containing a pair (z,c), for  *)
(*    p subadditive and positively homogeneous on V (the classical choice of *)
(*    c as the sup of r - p(x - z) over the graph).                          *)
(*  - LIB_RIESZ_GRAPH_UNIONS: unions of chains of graphs are graphs.         *)
(*  - LIB_RIESZ_HAHN_BANACH: a linear functional f on a subspace W of V with *)
(*    f <= p on W extends to a linear L on V with L <= p on V, for p real    *)
(*    valued, subadditive and positively homogeneous on V.                   *)
(*  - LIB_RIESZ_CONE_MINORANT: the cone form used in                         *)
(*    RH/rh_pressure_measure_sandwich.ml: a convex cone C of pairs (x,y)     *)
(*    over V, with every x in V having some (x,y) in C, pairs (zero          *)
(*    function,y) in C only for y >= 0, and (x,0) in C for x <= 0, has a     *)
(*    positive linear minorant: a linear L on V, nonnegative on nonnegative  *)
(*    functions, with L x <= y for every (x,y) in C. It follows from         *)
(*    LIB_RIESZ_HAHN_BANACH applied to the sublinear p, the infimum of the y *)
(*    with (x,y) in C, and the zero functional on the zero subspace.         *)
(*  - LIB_RIESZ_ARITH, LIB_RIESZ_ARITH2 are small arithmetic helpers.        *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/wo.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;


let lib_riesz_graph = new_definition
 `lib_riesz_graph (V:(A->real)->bool) (p:(A->real)->real)
                  (G:((A->real)#real)->bool) <=>
    (!x r. (x,r) IN G ==> x IN V) /\
    (!x r s. (x,r) IN G /\ (x,s) IN G ==> r = s) /\
    (!x r y s. (x,r) IN G /\ (y,s) IN G ==> ((\a. x a + y a),r + s) IN G) /\
    (!c x r. (x,r) IN G ==> ((\a. c * x a),c * r) IN G) /\
    (!x r. (x,r) IN G ==> r <= p x)`;;

let LIB_RIESZ_ARITH = prove
 (`(!t c P r. &0 < t /\ c <= P - inv t * r ==> r + t * c <= t * P) /\
   (!u c P r. &0 < u /\ inv u * r - P <= c ==> r - u * c <= u * P)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `t * c <= t * (P - inv t * r)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `t * (P - inv t * r) = t * P - r` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
    SUBGOAL_THEN `u * (inv u * r - P) <= u * c` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `u * (inv u * r - P) = r - u * P` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC]]);;

let LIB_RIESZ_ARITH2 = prove
 (`!c u v. &0 < c
           ==> (inv c * u <= v <=> u <= c * v) /\
               (u <= inv c * v <=> c * u <= v)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`inv c * u`; `v:real`; `c:real`] REAL_LE_LMUL_EQ);
    MP_TAC(SPECL [`u:real`; `inv c * v`; `c:real`] REAL_LE_LMUL_EQ)] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]);;

let LIB_RIESZ_GRAPH_EXTEND = prove
 (`!(V:(A->real)->bool) p G z.
        (!x y. x IN V /\ y IN V ==> (\a. x a + y a) IN V) /\
        (!c x. x IN V ==> (\a. c * x a) IN V) /\
        (!x y. x IN V /\ y IN V ==> p (\a. x a + y a) <= p x + p y) /\
        (!c x. &0 < c /\ x IN V ==> p (\a. c * x a) = c * p x) /\
        lib_riesz_graph V p G /\ ~(G = {}) /\
        z IN V /\ ~(?r. (z,r) IN G)
        ==> ?G'. lib_riesz_graph V p G' /\ G SUBSET G' /\ ?r. (z,r) IN G'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_riesz_graph] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vadd") (CONJUNCTS_THEN2 (LABEL_TAC "vmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "psub") (CONJUNCTS_THEN2 (LABEL_TAC "phom")
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "gV") (CONJUNCTS_THEN2 (LABEL_TAC "gfun")
        (CONJUNCTS_THEN2 (LABEL_TAC "gadd") (CONJUNCTS_THEN2 (LABEL_TAC "gmul")
          (LABEL_TAC "gdom")))))
      STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!x r y s. (x,r) IN G /\ (y,s) IN G
              ==> r - p (\a. (x:A->real) a + -- &1 * z a) <= p (\a. y a + z a) - s`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((x:A->real) IN V /\ (y:A->real) IN V) /\ r + s <= p (\a. x a + y a)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
    REMOVE_THEN "psub" (MP_TAC o SPECL
     [`\a. (x:A->real) a + -- &1 * z a`; `\a. (y:A->real) a + z a`]) THEN
    REWRITE_TAC[REAL_ARITH `(x + -- &1 * z) + (y + z) = x + y`] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A->real` (X_CHOOSE_TAC `r0:real`)) THEN
  MP_TAC(ISPEC
   `IMAGE (\u. SND u - p (\a. (FST u:A->real) a + -- &1 * z a)) G` SUP) THEN
  ABBREV_TAC
   `c = sup (IMAGE (\u. SND u - p (\a. (FST u:A->real) a + -- &1 * z a)) G)` THEN
  ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
  ANTS_TAC THENL
   [EXISTS_TAC `p (\a. (x0:A->real) a + z a) - r0` THEN ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cge") (LABEL_TAC "cle"))] THEN
  SUBGOAL_THEN `!y s. (y,s) IN G ==> c <= p (\a. (y:A->real) a + z a) - s`
  (LABEL_TAC "cle2") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "cle" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{((\a. (x:A->real) a + t * z a),r + t * c) | x,r,t | (x,r) IN G}` THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ; SUBSET; FORALL_PAIR_THM; IMP_CONJ; LEFT_IMP_EXISTS_THM;
    RIGHT_IMP_FORALL_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "vadd" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`w:A->real`; `q1:real`; `q2:real`; `x1:A->real`;
      `r1:real`; `t1:real`; `x2:A->real`; `r2:real`; `t2:real`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `!a. (x1:A->real) a + t1 * z a = x2 a + t2 * z a`
    (LABEL_TAC "pw") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `t1:real = t2` THENL
     [SUBGOAL_THEN `x1:A->real = x2` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[FUN_EQ_THM]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(?r. ((z:A->real),r) IN (G:((A->real)#real)->bool))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `inv(t1 - t2) * r2 + --inv(t1 - t2) * r1` THEN
    SUBGOAL_THEN `z = (\a. inv(t1 - t2) * (x2:A->real) a + --inv(t1 - t2) * x1 a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
      USE_THEN "pw" (MP_TAC o SPEC `a:A`) THEN UNDISCH_TAC `~(t1:real = t2)` THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`w1:A->real`; `q1:real`; `w2:A->real`; `q2:real`;
      `x1:A->real`; `r1:real`; `t1:real`; `x2:A->real`; `r2:real`; `t2:real`] THEN
    REPEAT DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`\a. (x1:A->real) a + x2 a`; `r1 + r2:real`;
                          `t1 + t2:real`] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; CONJ_TAC THEN REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`k:real`; `w1:A->real`; `q1:real`; `x1:A->real`;
      `r1:real`; `t1:real`] THEN REPEAT DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`\a. k * (x1:A->real) a`; `k * r1:real`;
                          `k * t1:real`] THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; CONJ_TAC THEN REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`w1:A->real`; `q1:real`; `x1:A->real`; `r1:real`;
      `t1:real`] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!k. ((\a. k * (x1:A->real) a),k * r1) IN G` (LABEL_TAC "sc") THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `&0 < t1` THENL
     [REMOVE_THEN "cle2" (fun th ->
        USE_THEN "sc" (MP_TAC o MATCH_MP th o SPEC `inv t1`)) THEN
      REMOVE_THEN "phom" (MP_TAC o SPECL
       [`t1:real`; `\a. inv t1 * (x1:A->real) a + z a`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SIMP_TAC[REAL_FIELD `&0 < t ==> t * (inv t * x + z) = x + t * z`;
               ASSUME `&0 < t1`] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[LIB_RIESZ_ARITH];
      ALL_TAC] THEN
    ASM_CASES_TAC `t1 = &0` THENL
     [ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_ADD_RID; ETA_AX]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < --t1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "cge" (fun th ->
      USE_THEN "sc" (MP_TAC o MATCH_MP th o SPEC `inv(--t1)`)) THEN
    REMOVE_THEN "phom" (MP_TAC o SPECL
     [`--t1`; `\a. inv(--t1) * (x1:A->real) a + -- &1 * z a`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[ASSUME `&0 < --t1`; REAL_FIELD
     `&0 < --t ==> --t * (inv(--t) * x + -- &1 * z) = x + t * z`] THEN
    ASM_SMT_TAC[LIB_RIESZ_ARITH];
    MAP_EVERY X_GEN_TAC [`w1:A->real`; `q1:real`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`w1:A->real`; `q1:real`; `&0`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; ETA_AX];
    MAP_EVERY EXISTS_TAC [`c:real`; `\a:A. &0`; `&0`; `&1`] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN
    REMOVE_THEN "gmul" (MP_TAC o SPECL [`&0`; `x0:A->real`; `r0:real`]) THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO]]);;

let LIB_RIESZ_GRAPH_UNIONS = prove
 (`!(V:(A->real)->bool) p cc.
        (!G. G IN cc ==> lib_riesz_graph V p G) /\
        (!G H. G IN cc /\ H IN cc ==> G SUBSET H \/ H SUBSET G)
        ==> lib_riesz_graph V p (UNIONS cc)`,
  ASM_SMT_TAC[lib_riesz_graph; IN_UNIONS]);;

let LIB_RIESZ_HAHN_BANACH = prove
 (`!(V:(A->real)->bool) W (p:(A->real)->real) f.
        (!x y. x IN V /\ y IN V ==> (\a. x a + y a) IN V) /\
        (!c x. x IN V ==> (\a. c * x a) IN V) /\
        (!x y. x IN V /\ y IN V ==> p (\a. x a + y a) <= p x + p y) /\
        (!c x. &0 < c /\ x IN V ==> p (\a. c * x a) = c * p x) /\
        W SUBSET V /\ (\a. &0) IN W /\
        (!x y. x IN W /\ y IN W ==> (\a. x a + y a) IN W) /\
        (!c x. x IN W ==> (\a. c * x a) IN W) /\
        (!x y. x IN W /\ y IN W ==> f (\a. x a + y a) = f x + f y) /\
        (!c x. x IN W ==> f (\a. c * x a) = c * f x) /\
        (!x. x IN W ==> f x <= p x)
        ==> ?L. (!x y. x IN V /\ y IN V ==> L (\a. x a + y a) = L x + L y) /\
                (!c x. x IN V ==> L (\a. c * x a) = c * L x) /\
                (!x. x IN W ==> L x = f x) /\
                (!x. x IN V ==> L x <= p x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vadd") (CONJUNCTS_THEN2 (LABEL_TAC "vmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "psub") (CONJUNCTS_THEN2 (LABEL_TAC "phom")
    (CONJUNCTS_THEN2 (LABEL_TAC "wv") (CONJUNCTS_THEN2 (LABEL_TAC "w0")
     (CONJUNCTS_THEN2 (LABEL_TAC "wadd") (CONJUNCTS_THEN2 (LABEL_TAC "wmul")
      (CONJUNCTS_THEN2 (LABEL_TAC "fadd") (CONJUNCTS_THEN2 (LABEL_TAC "fmul")
       (LABEL_TAC "fp"))))))))))) THEN
  MP_TAC(ISPEC `\G:((A->real)#real)->bool.
                  lib_riesz_graph V p G /\
                  (!x. x IN W ==> (x,(f:(A->real)->real) x) IN G)`
         ZL_SUBSETS_UNIONS_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `{(x,(f:(A->real)->real) x) | x IN W}` THEN
      SUBGOAL_THEN `!x r. (x,r) IN {(x,(f:(A->real)->real) x) | x IN W} <=>
                          x IN W /\ r = f x` ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[lib_riesz_graph] THEN
      REPEAT CONJ_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[LIB_RIESZ_GRAPH_UNIONS; IN_UNIONS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:((A->real)#real)->bool`
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "gr") (LABEL_TAC "ext"))
       (LABEL_TAC "max"))) THEN
  SUBGOAL_THEN `!z. z IN V ==> ?r. ((z:A->real),r) IN (G:((A->real)#real)->bool)`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [ASM_SMT_TAC[LIB_RIESZ_GRAPH_EXTEND];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:(A->real)->real` THEN
  DISCH_THEN(LABEL_TAC "sel") THEN
  USE_THEN "gr" (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gfun")
    STRIP_ASSUME_TAC) o GEN_REWRITE_RULE I [lib_riesz_graph]) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "gfun" MATCH_MP_TAC THEN
    EXISTS_TAC `\a. (x:A->real) a + y a` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REMOVE_THEN "gfun" MATCH_MP_TAC THEN
    EXISTS_TAC `\a. c * (x:A->real) a` THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[];
    ASM_MESON_TAC[]]);;

let LIB_RIESZ_CONE_MINORANT = prove
 (`!(V:(A->real)->bool) (C:((A->real)#real)->bool).
        (!x y. x IN V /\ y IN V ==> (\a. x a + y a) IN V) /\
        (!c x. x IN V ==> (\a. c * x a) IN V) /\
        (!x y. (x,y) IN C ==> x IN V) /\
        ((\a. &0),&0) IN C /\
        (!x y x' y'. (x,y) IN C /\ (x',y') IN C
                     ==> ((\a. x a + x' a),y + y') IN C) /\
        (!c x y. &0 <= c /\ (x,y) IN C ==> ((\a. c * x a),c * y) IN C) /\
        (!x. x IN V ==> ?y. (x,y) IN C) /\
        (!y. ((\a. &0),y) IN C ==> &0 <= y) /\
        (!x. x IN V /\ (!a. x a <= &0) ==> (x,&0) IN C)
        ==> ?L. (!x y. x IN V /\ y IN V ==> L (\a. x a + y a) = L x + L y) /\
                (!c x. x IN V ==> L (\a. c * x a) = c * L x) /\
                (!x. x IN V /\ (!a. &0 <= x a) ==> &0 <= L x) /\
                (!x y. (x,y) IN C ==> L x <= y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vadd") (CONJUNCTS_THEN2 (LABEL_TAC "vmul")
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "c0")
    (CONJUNCTS_THEN2 (LABEL_TAC "cadd") (CONJUNCTS_THEN2 (LABEL_TAC "cmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "call") (CONJUNCTS_THEN2 (LABEL_TAC "cpos")
      (LABEL_TAC "cneg"))))))))) THEN
  ABBREV_TAC `q = \x:A->real. inf {y | (x,y) IN (C:((A->real)#real)->bool)}` THEN
  SUBGOAL_THEN
   `!x. x IN V
        ==> (!y. (x,y) IN C ==> (q:(A->real)->real) x <= y) /\
            (!b. (!y. (x,y) IN C ==> b <= y) ==> b <= q x)`
  (LABEL_TAC "inf") THENL
   [X_GEN_TAC `x:A->real` THEN DISCH_TAC THEN EXPAND_TAC "q" THEN
    MP_TAC(ISPEC `{y | ((x:A->real),y) IN (C:((A->real)#real)->bool)}` INF) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    USE_THEN "call" (MP_TAC o SPEC `\a. --(&1) * (x:A->real) a`) THEN
    ANTS_TAC THENL [USE_THEN "vmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `y0:real`) THEN EXISTS_TAC `--y0` THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "cpos" (MP_TAC o SPEC `y + y0`) THEN
    SUBGOAL_THEN `(\a:A. &0) = (\a. (x:A->real) a + (\a. --(&1) * x a) a)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL
     [USE_THEN "cadd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. (x,y) IN C ==> (q:(A->real)->real) x <= y) /\
    (!x b. x IN V /\ (!y. (x,y) IN C ==> b <= y) ==> b <= q x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:(A->real)->bool`; `{(\a:A. &0)}`; `q:(A->real)->real`;
                 `\x:A->real. &0`] LIB_RIESZ_HAHN_BANACH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SING; SUBSET; REAL_ADD_RID; REAL_MUL_RZERO] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A->real`; `x':A->real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!a b c. a - c <= b ==> a <= b + c`) THEN
      USE_THEN "q2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!a b c. a - b <= c ==> a - c <= b`) THEN
      USE_THEN "q2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y':real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `!a b c. a <= b + c ==> a - b <= c`) THEN
      ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM LIB_RIESZ_ARITH2] THEN
        USE_THEN "q2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[LIB_RIESZ_ARITH2] THEN
        ASM_SMT_TAC[];
        USE_THEN "q2" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "vmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[GSYM LIB_RIESZ_ARITH2] THEN
        USE_THEN "q1" MATCH_MP_TAC THEN
        SUBGOAL_THEN `(x:A->real) = (\a. inv c * (\a. c * x a) a)` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
          UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:(A->real)->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Ladd") (CONJUNCTS_THEN2 (LABEL_TAC "Lmul")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Lq")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A->real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(L:(A->real)->real) (\a. --(&1) * x a) <= q (\a. --(&1) * x a) /\
      q (\a. --(&1) * x a) <= &0`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `--(&1) * x <= &0 <=> &0 <= x`]; ALL_TAC] THEN
    REMOVE_THEN "Lmul" (MP_TAC o SPECL [`--(&1)`; `x:A->real`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_MESON_TAC[REAL_LE_TRANS]]);;
