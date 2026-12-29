(* ========================================================================= *)
(* Mazur's conjecture on the topology of rational points is false.           *)
(*                                                                           *)
(* B. Mazur conjectured that for a variety V over Q the topological closure  *)
(* of V(Q) in V(R) has at most finitely many connected components ("The      *)
(* topology of rational points", Experimental Mathematics 1 (1992), 35-45,   *)
(* Conjecture 3; see also "Questions of decidability and undecidability in   *)
(* number theory", J. Symbolic Logic 59 (1994)), and he observed that this   *)
(* would imply that Z is not a Diophantine subset of Q. But Z is a           *)
(* Diophantine subset of Q (H10/hilbert_tenth_over_q.ml), so the conjecture  *)
(* is false (M. Bhargava and A. Burungale remark on this consequence in "A   *)
(* Diophantine definition of Z in Q", arXiv 2611.16130, the paper that the   *)
(* proof in H10/ follows):                                                   *)
(*                                                                           *)
(*   MAZUR_CONJECTURE_FALSE                                                  *)
(*     |- ?n ph. (!j. j IN zvars ph ==> j < n) /\                            *)
(*               INFINITE                                                    *)
(*                (connected_components_of                                   *)
(*                  (subtopology (euclidean_space n)                         *)
(*                    (euclidean_space n closure_of                          *)
(*                       {x | x IN topspace(euclidean_space n) /\            *)
(*                            (!i. rational(x i)) /\                         *)
(*                            zval_real (\j. x(j + 1)) ph = &0})))           *)
(*                                                                           *)
(* There are a number n and a polynomial ph in n variables with integer      *)
(* coefficients such that the closure in R^n of the set of the rational      *)
(* zeros of ph has infinitely many connected components. In the statement:   *)
(*                                                                           *)
(* - euclidean_space n (Multivariate/metric.ml) is R^n in HOL Light's        *)
(*   general topology: its points are the functions x:num->real with         *)
(*   x i = 0 for every i outside 1..n (TOPSPACE_EUCLIDEAN_SPACE), with the   *)
(*   topology of the product; x 1, ..., x n are the coordinates of x. For    *)
(*   n = dimindex(:N) the coordinates are a homeomorphism of it with real^N  *)
(*   (HOMEOMORPHIC_MAPS_EUCLIDEAN_SPACE_EUCLIDEAN of                         *)
(*   Multivariate/topology.ml).                                              *)
(* - A polynomial with integer coefficients is a zterm                       *)
(*   (Elliptic/h10nonstd.ml): variables ZVar 0, ZVar 1, ..., integer         *)
(*   constants, sums and products. zval_real a ph is the value of ph when    *)
(*   ZVar j has the value a j, and zvars ph is the set of the j such that    *)
(*   ZVar j occurs in ph. Here ZVar j has the value x (j + 1), and by the    *)
(*   first conjunct every variable of ph is one of ZVar 0, ..., ZVar (n-1):  *)
(*   ph is a polynomial in the n coordinates, and the set in braces is the   *)
(*   set of the points of R^n with rational coordinates at which it is 0.    *)
(* - top closure_of s is the closure of s in the space top, and              *)
(*   connected_components_of (subtopology top c) is the set of the           *)
(*   connected components of c in the topology that top induces on c.        *)
(*                                                                           *)
(* The polynomial is the one of H10Q_INTEGERS_POLYNOMIAL, and every          *)
(* polynomial with its property is a counterexample:                         *)
(*                                                                           *)
(*   MAZUR_INTEGERS_POLYNOMIAL                                               *)
(*     |- !n ph. (!b. integer b <=>                                          *)
(*                    ?x. (!j. rational(x j)) /\ x 0 = b /\                  *)
(*                        zval_real x ph = &0) /\                            *)
(*               (!j. j IN zvars ph ==> j < n)                               *)
(*               ==> INFINITE (connected_components_of ...)                  *)
(*                                                                           *)
(* with the same set of components as above.                                 *)
(*                                                                           *)
(* The argument. Let s be the set of the rational zeros of ph in R^n and p   *)
(* the first coordinate, p x = x 1, a continuous map from R^n to R. By the   *)
(* property of ph the values of p on s are the integers. The integers are a  *)
(* closed subset of R, so p maps the closure of s into the integers as       *)
(* well. A connected subset c of the closure has a connected image p c, and  *)
(* a connected set of integers has at most one point: if it had two, a < b,  *)
(* it would contain a + 1/2. So p is constant on every connected component   *)
(* of the closure of s, and as every integer is a value of p on s, the       *)
(* components are at least as many as the integers.                          *)
(*                                                                           *)
(* The lemmas:                                                               *)
(*                                                                           *)
(* - MAZUR_CLOSED_IN_INTEGER, MAZUR_CONNECTED_IN_INTEGER: the integers are   *)
(*   closed in the real line, and a connected set of integers has at most    *)
(*   one point.                                                              *)
(* - MAZUR_INFINITE_COMPONENTS, the topological part: if a continuous real   *)
(*   function on a space maps a set s onto the integers, then the closure    *)
(*   of s has infinitely many connected components.                          *)
(* - MAZUR_ZVAL_REAL_AGREE, MAZUR_ZVARS_BOUND, MAZUR_ZVARS_FIRST: the value  *)
(*   of a zterm depends only on its variables; the variables of a zterm are  *)
(*   bounded; ZVar 0 occurs in a zterm with the property of                  *)
(*   H10Q_INTEGERS_POLYNOMIAL, so that n > 0 there.                          *)
(*                                                                           *)
(* Two remarks that are not formalized here. The counterexample is the zero  *)
(* set V of one polynomial in affine n-space over Q, and nothing is proved   *)
(* on its irreducibility; if V is reducible, one of its irreducible          *)
(* components over Q is a counterexample as well, since a finite union of    *)
(* sets with finitely many connected components has finitely many. And the   *)
(* closure is taken in R^n; the real zeros of ph are a closed subset V(R) of *)
(* R^n, so it is also the closure of the rational zeros in V(R).             *)
(*                                                                           *)
(* The file needs H10Q_INTEGERS_POLYNOMIAL of H10/hilbert_tenth_over_q.ml    *)
(* and zterm, zval_real, zvars of Elliptic/h10nonstd.ml, which that file     *)
(* loads. Of HOL Light it uses the general topology of Multivariate/         *)
(* metric.ml (closure_of, continuous_map, connected_in, the connected        *)
(* components, euclidean_space and the projections of a product),            *)
(* DISCRETE_IMP_CLOSED of Multivariate/topology.ml, REAL_CLOSED of           *)
(* Multivariate/realanalysis.ml, the comparison of cardinals of              *)
(* Library/card.ml and the integers and rationals of Library/floor.ml: all   *)
(* are read by the load of H10/hilbert_tenth_over_q.ml.                      *)
(* ========================================================================= *)

needs "H10/hilbert_tenth_over_q.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The integers in the real line: they are a closed set, as two of them at   *)
(* a distance below 1 are equal; and a connected set of integers has at      *)
(* most one point, as it is an interval: with integers a < b it would        *)
(* contain a + 1/2.                                                          *)
(* ------------------------------------------------------------------------- *)

let MAZUR_CLOSED_IN_INTEGER = prove
 (`closed_in euclideanreal integer`,
  REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED] THEN
  MATCH_MP_TAC DISCRETE_IMP_CLOSED THEN EXISTS_TAC `&1` THEN
  REWRITE_TAC[REAL_LT_01; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT; LIFT_EQ; IN] THEN
  MESON_TAC[REAL_EQ_INTEGERS_IMP]);;

let MAZUR_CONNECTED_IN_INTEGER = prove
 (`!s a b. connected_in euclideanreal s /\ s SUBSET integer /\
           a IN s /\ b IN s
           ==> a = b`,
  REWRITE_TAC[CONNECTED_IN_EUCLIDEANREAL; is_realinterval; SUBSET; IN] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`; `a + &1 / &2`]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:real`; `a:real`; `b + &1 / &2`]) THEN
  ASM_SMT_TAC[REAL_LT_INTEGERS; REAL_EQ_INTEGERS_IMP]);;

(* ------------------------------------------------------------------------- *)
(* The topological part: a continuous real function f on a space top that    *)
(* maps a set s onto the integers maps the closure of s into the integers,   *)
(* so it is constant on each connected component of the closure, and the     *)
(* components are at least as many as the integers.                          *)
(* ------------------------------------------------------------------------- *)

let MAZUR_INFINITE_COMPONENTS = prove
 (`!top (f:A->real) s.
        continuous_map (top,euclideanreal) f /\
        s SUBSET topspace top /\
        IMAGE f s = integer
        ==> INFINITE(connected_components_of
                      (subtopology top (top closure_of s)))`,
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->real) (top closure_of s) SUBSET integer`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS `euclideanreal closure_of IMAGE (f:A->real) s` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IMAGE_CLOSURE_SUBSET; CLOSURE_OF_MINIMAL;
                 MAZUR_CLOSED_IN_INTEGER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->bool) SUBSET
    UNIONS(connected_components_of (subtopology top (top closure_of s)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIONS_CONNECTED_COMPONENTS_OF; TOPSPACE_SUBTOPOLOGY] THEN
    ASM_SIMP_TAC[SUBSET_INTER; CLOSURE_OF_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `integer` CARD_LE_INFINITE) THEN
  REWRITE_TAC[INFINITE_INTEGER] THEN
  MATCH_MP_TAC CARD_LE_RELATIONAL_FULL THEN
  EXISTS_TAC `\(c:A->bool) (b:real). b IN IMAGE (f:A->real) c` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[MAZUR_CONNECTED_IN_INTEGER; CONNECTED_IN_CONTINUOUS_MAP_IMAGE;
    CONNECTED_IN_CONNECTED_COMPONENTS_OF; CONNECTED_IN_SUBTOPOLOGY;
    IMAGE_SUBSET; SUBSET_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials: the value of a zterm depends only on its variables, the      *)
(* variables of a zterm are bounded, and ZVar 0 occurs in a zterm ph such    *)
(* that the integers are the first coordinates of the rational zeros of ph:  *)
(* otherwise a rational zero y with y 0 = 0 would stay a zero when y 0 is    *)
(* changed to 1/2. (MAZUR_ZVAL_REAL_AGREE has the statement of ZVAL_AGREE of *)
(* Elliptic/h10testpoly.ml, a file of the optional link to logic, which this *)
(* load does not read.)                                                      *)
(* ------------------------------------------------------------------------- *)

let MAZUR_ZVAL_REAL_AGREE = prove
 (`!x y ph. (!j. j IN zvars ph ==> x j = y j)
            ==> zval_real x ph = zval_real y ph`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC zterm_INDUCT THEN
  REWRITE_TAC[zval_real; zvars; IN_SING; IN_UNION; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let MAZUR_ZVARS_BOUND = prove
 (`!ph. ?n. !j. j IN zvars ph ==> j < n`,
  MATCH_MP_TAC zterm_INDUCT THEN
  REWRITE_TAC[zvars; IN_SING; IN_UNION; NOT_IN_EMPTY; FORALL_UNWIND_THM2] THEN
  MESON_TAC[ARITH_RULE
   `(j:num) < j + 1 /\ (j < m ==> j < m + n /\ j < n + m)`]);;

let MAZUR_ZVARS_FIRST = prove
 (`!ph. (!b. integer b <=>
             ?x. (!j. rational(x j)) /\ x 0 = b /\ zval_real x ph = &0)
        ==> 0 IN zvars ph`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `&1 / &2` th) THEN MP_TAC(SPEC `&0` th)) THEN
  REWRITE_TAC[INTEGER_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`\j. if j = 0 then &1 / &2 else (y:num->real) j`;
                `y:num->real`; `ph:zterm`] MAZUR_ZVAL_REAL_AGREE) THEN
  MP_TAC(SPEC `&1 / &2` REAL_ABS_INTEGER_LEMMA) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SMT_TAC[RATIONAL_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a polynomial ph with the property of                      *)
(* H10Q_INTEGERS_POLYNOMIAL and a bound n of its variables. The first        *)
(* coordinate maps the set s of the rational zeros of ph in R^n onto the     *)
(* integers: a point x of s gives the rational zero j |-> x (j + 1) of ph,   *)
(* so x 1 is an integer; and a rational zero y of ph with y 0 = b gives the  *)
(* point (y 0, ..., y (n - 1)) of s, since the variables of ph are below n.  *)
(* ------------------------------------------------------------------------- *)

let MAZUR_INTEGERS_POLYNOMIAL = prove
 (`!n ph.
      (!b. integer b <=>
           ?x. (!j. rational(x j)) /\ x 0 = b /\ zval_real x ph = &0) /\
      (!j. j IN zvars ph ==> j < n)
      ==> INFINITE
           (connected_components_of
             (subtopology (euclidean_space n)
               (euclidean_space n closure_of
                  {x | x IN topspace(euclidean_space n) /\
                       (!i. rational(x i)) /\
                       zval_real (\j. x(j + 1)) ph = &0})))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `0 < n ==> 1 <= n`) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MAZUR_ZVARS_FIRST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MAZUR_INFINITE_COMPONENTS THEN
  EXISTS_TAC `\x:num->real. x 1` THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[euclidean_space; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
             CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_UNIV];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `b:real` THEN
  GEN_REWRITE_TAC RAND_CONV [IN] THEN ASM_REWRITE_TAC[] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->real` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `\j. (y:num->real)(j + 1)` THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i. if 1 <= i /\ i <= n then (y:num->real)(i - 1) else &0` THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SPACE; IN_ELIM_THM; IN_NUMSEG] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL; SUB_REFL];
    SIMP_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RATIONAL_CLOSED];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `zval_real y ph` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MAZUR_ZVAL_REAL_AGREE THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ADD_SUB;
                 ARITH_RULE `1 <= j + 1 /\ (j + 1 <= n <=> j < n)`]]);;

(* ------------------------------------------------------------------------- *)
(* Mazur's conjecture is false.                                              *)
(* ------------------------------------------------------------------------- *)

let MAZUR_CONJECTURE_FALSE = prove
 (`?n ph. (!j. j IN zvars ph ==> j < n) /\
          INFINITE
           (connected_components_of
             (subtopology (euclidean_space n)
               (euclidean_space n closure_of
                  {x | x IN topspace(euclidean_space n) /\
                       (!i. rational(x i)) /\
                       zval_real (\j. x(j + 1)) ph = &0})))`,
  X_CHOOSE_TAC `ph:zterm` H10Q_INTEGERS_POLYNOMIAL THEN
  X_CHOOSE_TAC `n:num` (SPEC `ph:zterm` MAZUR_ZVARS_BOUND) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `ph:zterm`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MAZUR_INTEGERS_POLYNOMIAL THEN ASM_REWRITE_TAC[]);;

prioritize_real();;
prioritize_num();;
