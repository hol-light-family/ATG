(* ========================================================================= *)
(* Matching affine pairs. For finite sets of pairs s and t, Fourier-Motzkin  *)
(* elimination supplies a finite set of matches in the convex hulls; any     *)
(* upper bound on the matched evaluations at X is realized as an upper       *)
(* bound for all p in s, q in t on a common splitting P + Q = X              *)
(* (RH_PAIR_MATCHING). Used for exact infimal convolution and to recognize   *)
(* affine minorants of finite maxima.                                        *)
(*                                                                           *)
(* Encoding. Pairs are real^(2,1)finite_sum (RH/rh_pressure_pl_pair.ml:      *)
(* rh_pair_site, rh_pair_b, rh_pair_mk, rh_pair_eval), PL functions the      *)
(* type pl (RH/rh_pressure_pl_basic.ml). A finite set of pairs is a FINITE   *)
(* set of pairs, a finite set of matches a FINITE set of HOL pairs of pairs  *)
(* (with the components FST x, SND x); the convex hull of s is               *)
(* convex hull s; the finite maximum of the pairs of s is                    *)
(* rh_pl_finset_sup s rh_pair_pl (s nonempty); that the pair p is a          *)
(* minorant of f is rh_pl_le (rh_pair_pl p) f; a convex set A is convex A.   *)
(* The elimination lemmas RH_PAIR_MOTZKIN_BETWEEN, _ONE, _PLANE (in real^N)  *)
(* and RH_PAIR_DOMINATED_OF_LE are internal.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_pl_cvx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PAIR_MOTZKIN_BETWEEN = prove
 (`!(s:A->bool) (t:B->bool) f g.
        FINITE s /\ FINITE t /\ (!x y. x IN s /\ y IN t ==> f x <= g y)
        ==> ?c. (!x. x IN s ==> f x <= c) /\ (!y. y IN t ==> c <= g y)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_CASES_TAC `t:B->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY];
      EXISTS_TAC `inf (IMAGE (g:B->real) t)` THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
      MP_TAC(ISPEC `IMAGE (g:B->real) t` INF_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE]];
    EXISTS_TAC `sup (IMAGE (f:A->real) s)` THEN
    ASM_SMT_TAC[SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]]);;

let RH_PAIR_MOTZKIN_DIV_LE_DIV = prove
 (`!a b u v. u < &0 /\ &0 < v /\ b * u <= a * v ==> a / u <= b / v`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN `b / v - a / u = (a * v - b * u) / --(u * v)` SUBST1_TAC THENL
   [UNDISCH_TAC `u < &0` THEN UNDISCH_TAC `&0 < v` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH `--(u * v) = --u * v`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]);;

let RH_PAIR_MOTZKIN_DIV_NEG_LE = prove
 (`!x y z. z < &0 ==> (x / z <= y <=> y * z <= x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x / z = --x / --z` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_NEG] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < --z <=> z < &0`] THEN
    REAL_ARITH_TAC]);;

let RH_PAIR_MOTZKIN_ONE = prove
 (`!(s:real^N->bool) d.
        FINITE s
        ==> ?t. FINITE t /\
                (!x. x IN t ==> x IN convex hull s /\ d dot x = &0) /\
                (!l r. (!x. x IN t ==> l dot x <= r)
                       ==> ?a. !x. x IN s ==> l dot x + (d dot x) * a <= r)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{x | x IN s /\ (d:real^N) dot x = &0} UNION
    IMAGE (\z. ((d dot SND z) / (d dot SND z - d dot FST z)) % FST z +
               (--(d dot FST z) / (d dot SND z - d dot FST z)) % SND z)
          ({x | x IN s /\ (d:real^N) dot x < &0} CROSS
           {y | y IN s /\ &0 < (d:real^N) dot y})` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_CROSS; FINITE_RESTRICT];
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                IN_CROSS; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[HULL_INC]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:real^N`; `y:real^N`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (d:real^N) dot y - d dot x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[convex] CONVEX_CONVEX_HULL) THEN
      ASM_SIMP_TAC[HULL_INC] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < (d:real^N) dot y - d dot x` THEN
        CONV_TAC REAL_FIELD];
      ASM_SMT_TAC[DOT_RADD; DOT_RMUL]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              IN_CROSS; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "flat") (LABEL_TAC "mix")) THEN
  MP_TAC(ISPECL
   [`{x | x IN s /\ (d:real^N) dot x < &0}`;
    `{y | y IN s /\ &0 < (d:real^N) dot y}`;
    `\x:real^N. (r - l dot x) / (d dot x)`;
    `\x:real^N. (r - l dot x) / (d dot x)`]
   RH_PAIR_MOTZKIN_BETWEEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "mix" (MP_TAC o SPECL [`x:real^N`; `y:real^N`]) THEN
    ASM_REWRITE_TAC[DOT_RADD; DOT_RMUL] THEN
    SUBGOAL_THEN `&0 < (d:real^N) dot y - d dot x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `((d dot y) / (d dot y - d dot x)) * ((l:real^N) dot x) +
      (--(d dot x) / (d dot y - d dot x)) * (l dot y) =
      ((d dot y) * (l dot x) - (d dot x) * (l dot y)) /
      ((d:real^N) dot y - d dot x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (d:real^N) dot y - d dot x` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ; RH_PAIR_MOTZKIN_DIV_LE_DIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real`
    (CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B"))) THEN
  EXISTS_TAC `a:real` THEN ASM_SMT_TAC[RH_PAIR_MOTZKIN_DIV_NEG_LE;
    REAL_LE_RDIV_EQ]);;

let RH_PAIR_MOTZKIN_PLANE = prove
 (`!(s:real^N->bool) d1 d2.
        FINITE s
        ==> ?t. FINITE t /\
                (!x. x IN t
                     ==> x IN convex hull s /\ d1 dot x = &0 /\
                         d2 dot x = &0) /\
                (!l r. (!x. x IN t ==> l dot x <= r)
                       ==> ?a b. !x. x IN s
                                     ==> l dot x + (d1 dot x) * a +
                                         (d2 dot x) * b <= r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^N->bool`; `d1:real^N`] RH_PAIR_MOTZKIN_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:real^N->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "e1")))) THEN
  MP_TAC(ISPECL [`s1:real^N->bool`; `d2:real^N`] RH_PAIR_MOTZKIN_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real^N->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "m2") (LABEL_TAC "e2")))) THEN
  EXISTS_TAC `t:real^N->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
    REMOVE_THEN "m2" (MP_TAC o SPEC `x:real^N`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `convex hull s1 SUBSET convex hull (s:real^N->bool) /\
      convex hull s1 SUBSET {y:real^N | d1 dot y = &0}`
    MP_TAC THENL
     [ASM_SIMP_TAC[HULL_MINIMAL; CONVEX_CONVEX_HULL; CONVEX_HYPERPLANE; SUBSET;
        IN_ELIM_THM];
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "e2" (MP_TAC o SPECL [`l:real^N`; `r:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:real` ASSUME_TAC) THEN
    REMOVE_THEN "e1" (MP_TAC o SPECL [`l + b % d2:real^N`; `r:real`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[DOT_LADD; DOT_LMUL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`] THEN
    ASM_SMT_TAC[DOT_LADD; DOT_LMUL]]);;

let RH_PAIR_BASIS_DOT = prove
 (`!k (p:real^(2,1)finite_sum).
        1 <= k /\ k <= 2
        ==> pastecart (basis k:real^2) (vec 0:real^1) dot p =
            (rh_pair_site p)$k`,
  ASM_SMT_TAC[PASTECART_FST_SND; DOT_PASTECART; DOT_BASIS; DIMINDEX_2;
    DOT_LZERO; rh_pair_site]);;

let RH_PAIR_EVAL_DOT = prove
 (`!(X:real^2) (p:real^(2,1)finite_sum).
        pastecart X (lift(&1)) dot p = rh_pair_eval p X`,
  ASM_SMT_TAC[PASTECART_FST_SND; DOT_PASTECART; rh_pair_eval; rh_pair_site;
    rh_pair_b; DOT_1; drop; LIFT_DROP; DOT_SYM]);;

let RH_PAIR_B_DOT = prove
 (`!(p:real^(2,1)finite_sum).
        pastecart (vec 0:real^2) (lift(&1)) dot p = rh_pair_b p`,
  ASM_SMT_TAC[PASTECART_FST_SND; DOT_PASTECART; DOT_LZERO; rh_pair_b;
    DOT_1; drop; LIFT_DROP]);;

let RH_PAIR_SITE_DIFF_DOT = prove
 (`!k (p:real^(2,1)finite_sum) q.
        1 <= k /\ k <= 2
        ==> pastecart (--(pastecart (basis k:real^2) (vec 0:real^1)))
                      (pastecart (basis k) (vec 0)) dot pastecart p q =
            (rh_pair_site q)$k - (rh_pair_site p)$k`,
  SIMP_TAC[DOT_PASTECART; DOT_LNEG; RH_PAIR_BASIS_DOT] THEN REAL_ARITH_TAC);;

let RH_PAIR_MATCH_L_DOT = prove
 (`!(X:real^2) (p:real^(2,1)finite_sum) q.
        pastecart (pastecart X (lift(&1)))
                  (pastecart (vec 0:real^2) (lift(&1))) dot pastecart p q =
        rh_pair_eval p X + rh_pair_b q`,
  REWRITE_TAC[DOT_PASTECART; RH_PAIR_EVAL_DOT; RH_PAIR_B_DOT]);;

let RH_PAIR_MATCHING = prove
 (`!s t:real^(2,1)finite_sum->bool.
        FINITE s /\ FINITE t
        ==> ?u. FINITE u /\
                (!x. x IN u
                     ==> FST x IN convex hull s /\ SND x IN convex hull t /\
                         rh_pair_site (FST x) = rh_pair_site (SND x)) /\
                (!(X:real^2) r.
                    (!x. x IN u
                         ==> rh_pair_eval (FST x) X + rh_pair_b (SND x) <= r)
                    ==> ?P Q. P + Q = X /\
                              !p q. p IN s /\ q IN t
                                    ==> rh_pair_eval p P + rh_pair_eval q Q
                                        <= r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(s:real^(2,1)finite_sum->bool) PCROSS (t:real^(2,1)finite_sum->bool)`;
    `pastecart (--(pastecart (basis 1:real^2) (vec 0:real^1)))
               (pastecart (basis 1:real^2) (vec 0:real^1))`;
    `pastecart (--(pastecart (basis 2:real^2) (vec 0:real^1)))
               (pastecart (basis 2:real^2) (vec 0:real^1))`]
    RH_PAIR_MOTZKIN_PLANE) THEN
  ASM_SIMP_TAC[FINITE_PCROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w:real^((2,1)finite_sum,(2,1)finite_sum)finite_sum->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "we")))) THEN
  EXISTS_TAC
   `IMAGE (\z:real^((2,1)finite_sum,(2,1)finite_sum)finite_sum.
             fstcart z,sndcart z) w` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PASTECART] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MAP_EVERY X_GEN_TAC [`p:real^(2,1)finite_sum`;
      `q:real^(2,1)finite_sum`] THEN
    DISCH_TAC THEN
    REMOVE_THEN "wm" (MP_TAC o SPEC
     `pastecart (p:real^(2,1)finite_sum) (q:real^(2,1)finite_sum)`) THEN
    ASM_SIMP_TAC[CONVEX_HULL_PCROSS; PASTECART_IN_PCROSS; RH_PAIR_SITE_DIFF_DOT;
      ARITH] THEN ASM_SMT_TAC[CART_EQ; DIMINDEX_2];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "hX") THEN
  REMOVE_THEN "we" (MP_TAC o SPECL
   [`pastecart (pastecart (X:real^2) (lift(&1)))
               (pastecart (vec 0:real^2) (lift(&1)))`; `r:real`]) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PASTECART] THEN
    ASM_SMT_TAC[RH_PAIR_MATCH_L_DOT; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:real` (X_CHOOSE_THEN
    `a2:real` (LABEL_TAC "ab"))) THEN
  EXISTS_TAC `X - vector[a1; a2]:real^2` THEN
  EXISTS_TAC `vector[a1; a2]:real^2` THEN REWRITE_TAC[VECTOR_SUB_ADD] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REMOVE_THEN "ab" (MP_TAC o SPEC
   `pastecart (p:real^(2,1)finite_sum) (q:real^(2,1)finite_sum)`) THEN
  ASM_SIMP_TAC[PASTECART_IN_PCROSS; RH_PAIR_MATCH_L_DOT; RH_PAIR_SITE_DIFF_DOT;
    ARITH; rh_pair_eval; DOT_RSUB; DOT_2; VECTOR_2] THEN REAL_ARITH_TAC);;

let RH_PAIR_DOMINATED_OF_LE = prove
 (`!(s:real^(2,1)finite_sum->bool) a.
        FINITE s /\ ~(s = {}) /\
        rh_pl_le (rh_pair_pl a) (rh_pl_finset_sup s rh_pair_pl)
        ==> ?p. p IN convex hull s /\ rh_pair_site p = rh_pair_site a /\
                rh_pair_b a <= rh_pair_b p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_pl_le] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THEN
  ASM_SIMP_TAC[RH_PAIR_PL_APPLY; RH_PL_SUP_PRIME_APPLY] THEN
  DISCH_THEN(LABEL_TAC "ha") THEN
  MP_TAC(ISPECL [`s:real^(2,1)finite_sum->bool`;
                 `{rh_pair_mk (rh_pair_site (a:real^(2,1)finite_sum))
                              (--(rh_pair_b a))}`] RH_PAIR_MATCHING) THEN
  ASM_REWRITE_TAC[FINITE_SING; CONVEX_HULL_SING; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `u:(real^(2,1)finite_sum#real^(2,1)finite_sum)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "um") (LABEL_TAC "ue")))) THEN
  SUBGOAL_THEN
   `!r. (!x. x IN u ==> rh_pair_eval (FST x) (vec 0) + rh_pair_b (SND x) <= r)
        ==> &0 <= r`
  (LABEL_TAC "h") THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REMOVE_THEN "ue" (MP_TAC o SPECL [`vec 0:real^2`; `r:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:real^2` (X_CHOOSE_THEN `Q:real^2`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `Q:real^2 = --P` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `P + Q:real^2 = vec 0` THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "ha" (MP_TAC o SPEC `P:real^2`) THEN
    ASM_SMT_TAC[SUP_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE;
      RH_PAIR_MK_APPLY; DOT_RNEG; rh_pair_eval];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `u:(real^(2,1)finite_sum#real^(2,1)finite_sum)->bool = {}` THENL
   [REMOVE_THEN "h" (MP_TAC o SPEC `-- &1`) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `IMAGE (\x:real^(2,1)finite_sum#real^(2,1)finite_sum.
             rh_pair_eval (FST x) (vec 0) + rh_pair_b (SND x)) u`
   SUP_FINITE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x0:real^(2,1)finite_sum#real^(2,1)finite_sum`
     STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  REMOVE_THEN "h" (MP_TAC o SPEC
   `sup (IMAGE (\x:real^(2,1)finite_sum#real^(2,1)finite_sum.
                  rh_pair_eval (FST x) (vec 0) + rh_pair_b (SND x)) u)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "um" (MP_TAC o SPEC
   `x0:real^(2,1)finite_sum#real^(2,1)finite_sum`) THEN
  ASM_SMT_TAC[RH_PAIR_MK_PROJ; RH_PAIR_APPLY_ZERO]);;

let RH_PAIR_MEM_OF_LE = prove
 (`!(A:real^(2,1)finite_sum->bool) s p.
        convex A /\
        (!x a b. b <= a /\ rh_pair_mk x a IN A ==> rh_pair_mk x b IN A) /\
        FINITE s /\ ~(s = {}) /\ s SUBSET A /\
        rh_pl_le (rh_pair_pl p) (rh_pl_finset_sup s rh_pair_pl)
        ==> p IN A`,
  ASM_SMT_TAC[RH_PAIR_DOMINATED_OF_LE; HULL_MINIMAL; RH_PAIR_MK_PROJ]);;

let RH_PAIR_PL_LE_OF_MEM_CONVEX_HULL = prove
 (`!(s:real^(2,1)finite_sum->bool) p.
        FINITE s /\ ~(s = {}) /\ p IN convex hull s
        ==> rh_pl_le (rh_pair_pl p) (rh_pl_finset_sup s rh_pair_pl)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `convex hull s SUBSET
    {p:real^(2,1)finite_sum |
       !P. rh_pair_eval p P <= sup (IMAGE (\i. rh_pair_eval i P) s)}`
  MP_TAC THENL
   [MATCH_MP_TAC HULL_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:real^(2,1)finite_sum` THEN DISCH_TAC THEN
      X_GEN_TAC `P:real^2` THEN
      MP_TAC(ISPEC `IMAGE (\i. rh_pair_eval i P)
                      (s:real^(2,1)finite_sum->bool)` SUP_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE];
      REWRITE_TAC[convex; IN_ELIM_THM; RH_PAIR_ADD_APPLY;
                  RH_PAIR_SMUL_APPLY] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN X_GEN_TAC `P:real^2` THEN
      TRANS_TAC REAL_LE_TRANS `u * sup (IMAGE (\i. rh_pair_eval i P)
        (s:real^(2,1)finite_sum->bool)) + v * sup (IMAGE (\i. rh_pair_eval i P)
        s)` THEN
      ASM_SMT_TAC[REAL_LE_ADD2; REAL_LE_LMUL; REAL_ADD_RDISTRIB; REAL_MUL_LID]];
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; rh_pl_le; RH_PAIR_PL_APPLY;
      RH_PL_SUP_PRIME_APPLY]]);;

let RH_PAIR_PL_LE_IFF = prove
 (`!p q:real^(2,1)finite_sum.
        rh_pl_le (rh_pair_pl p) (rh_pair_pl q) <=>
        rh_pair_site p = rh_pair_site q /\ rh_pair_b p <= rh_pair_b q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_pl_le; RH_PAIR_PL_APPLY; rh_pair_eval] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[DOT_RZERO]] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    ABBREV_TAC
     `e = (rh_pair_site p - rh_pair_site q) dot
          (rh_pair_site p - rh_pair_site (q:real^(2,1)finite_sum))` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `((rh_pair_b q - rh_pair_b p + &1) / e) %
      (rh_pair_site p - rh_pair_site (q:real^(2,1)finite_sum))`) THEN
    ASM_SMT_TAC[DOT_LSUB; DOT_RMUL; REAL_DIV_RMUL; DOT_POS_LT; VECTOR_SUB_EQ];
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_LADD]]);;
