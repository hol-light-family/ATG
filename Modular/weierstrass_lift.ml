(* ========================================================================= *)
(* Lifting a holomorphic map into the cubic of a lattice to the plane.       *)
(*                                                                           *)
(* For a lattice with basis w1, w2 and the functions of                      *)
(* Modular/weierstrass.ml, the cubic y^2 = 4 x^3 - g2 x - g3 is parametrized *)
(* by u |-> (wp u, wp' u), and the invariant differential dx / y pulls back  *)
(* to du. Conversely, let X, Y, U be holomorphic on a connected open set s   *)
(* with Y^2 = 4 X^3 - g2 X - g3 and                                          *)
(*                                                                           *)
(*      X' = Y U',     Y' = (6 X^2 - g2 / 2) U'     on s.                    *)
(*                                                                           *)
(* Then there is a constant c with U z + c off the lattice and               *)
(* (X z, Y z) = (wp(U z + c), wp'(U z + c)) for all z in s                   *)
(* (LATTICE_WP_LIFT). When Y has no zero in s the second differential        *)
(* equation follows from the first and the cubic (LATTICE_WP_LIFT_NONZERO),  *)
(* and when in addition U tends to 0 and X to infinity along some net, the   *)
(* constant is a period and can be dropped (LATTICE_WP_LIFT_NORMALIZED).     *)
(*                                                                           *)
(* The proof: a pair of holomorphic functions on a connected open set that   *)
(* solves a linear system p' = a p + b q, q' = c p + d q with holomorphic    *)
(* coefficients and vanishes at one point vanishes identically, since all    *)
(* its higher derivatives vanish there (HOLOMORPHIC_LINEAR_SYSTEM_ZERO).     *)
(* For a holomorphic V with X' = Y V' and Y' = (6 X^2 - g2 / 2) V', the      *)
(* differences p = wp o V - X and q = wp' o V - Y solve such a system where  *)
(* V is off the lattice, by wp'' = 6 wp^2 - g2 / 2 (LATTICE_WP_LIFT_LOCAL).  *)
(* So the set of the points z of s with V z off the lattice and (X z, Y z) = *)
(* (wp(V z), wp'(V z)) is open; its complement in s is open as well, because *)
(* wp has a pole at every point of the lattice (LATTICE_WP_POLE) while X is  *)
(* locally bounded; hence one point of agreement gives agreement on all of s *)
(* (LATTICE_WP_LIFT_INITIAL_VALUE; the equation of the cubic is not used     *)
(* here). With V = U + c, a point of agreement exists for a suitable         *)
(* constant c because every point of the cubic is (wp u, wp' u) for some u   *)
(* off the lattice (LATTICE_WP_UNIFORMIZATION of                             *)
(* Modular/weierstrass_addition.ml).                                         *)
(* ========================================================================= *)

needs "Modular/weierstrass_addition.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

let HOLOMORPHIC_LINEAR_SYSTEM_ZERO_LEMMA_1 = prove
 (`!(f:complex->complex) (g:complex->complex) (s:complex->bool)
    (z:complex) (n:num).
        open s /\ f holomorphic_on s /\ g holomorphic_on s /\ z IN s /\
        (!m. m <= n ==> higher_complex_derivative m g z = Cx(&0))
        ==> higher_complex_derivative n (\w. f w * g w) z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HIGHER_COMPLEX_DERIVATIVE_MUL; GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
  ASM_SMT_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* A linear system of two differential equations with holomorphic            *)
(* coefficients has only the zero solution through zero: by Leibniz's rule   *)
(* and induction all higher derivatives of the solution vanish at the point. *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_LINEAR_SYSTEM_ZERO = prove
 (`!(s:complex->bool) (a:complex->complex) (b:complex->complex)
    (c:complex->complex) (d:complex->complex) (p:complex->complex)
    (q:complex->complex) (z0:complex).
        open s /\ connected s /\
        a holomorphic_on s /\ b holomorphic_on s /\
        c holomorphic_on s /\ d holomorphic_on s /\
        p holomorphic_on s /\ q holomorphic_on s /\
        (!z. z IN s
             ==> complex_derivative p z = a z * p z + b z * q z /\
                 complex_derivative q z = c z * p z + d z * q z) /\
        z0 IN s /\ p z0 = Cx(&0) /\ q z0 = Cx(&0)
        ==> !z. z IN s ==> p z = Cx(&0) /\ q z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n m. m <= n
          ==> higher_complex_derivative m (p:complex->complex) z0 = Cx(&0) /\
              higher_complex_derivative m (q:complex->complex) z0 = Cx(&0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SMT_TAC[higher_complex_derivative];
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[LE] THEN STRIP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[higher_complex_derivative_alt] THEN
    SUBGOAL_THEN
     `higher_complex_derivative n (complex_derivative p) z0 =
      higher_complex_derivative n (\w:complex. a w * p w + b w * q w) z0 /\
      higher_complex_derivative n (complex_derivative q) z0 =
      higher_complex_derivative n (\w:complex. c w * p w + d w * q w) z0`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; HOLOMORPHIC_ON_ADD;
                   HOLOMORPHIC_ON_MUL];
      ALL_TAC] THEN
    MP_TAC(GEN `f:complex->complex` (GEN `g:complex->complex` (ISPECL
     [`f:complex->complex`; `g:complex->complex`; `s:complex->bool`;
      `z0:complex`; `n:num`] HOLOMORPHIC_LINEAR_SYSTEM_ZERO_LEMMA_1))) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(GEN `f:complex->complex` (GEN `g:complex->complex` (ISPECL
     [`f:complex->complex`; `g:complex->complex`; `s:complex->bool`;
      `n:num`; `z0:complex`] HIGHER_COMPLEX_DERIVATIVE_ADD))) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:complex. z IN s ==> p z = Cx(&0)) /\
    (!z:complex. z IN s ==> q z = Cx(&0))`
   (fun th -> SIMP_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED THEN
  EXISTS_TAC `z0:complex` THEN ASM_MESON_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The function wp has a pole at every point of the lattice.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_POLE = prove
 (`!(w1:complex) (w2:complex) (l:complex) (B:real).
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> ?d. &0 < d /\
                !u:complex. ~(u = l) /\ norm(u - l) < d
                            ==> B <= norm(lattice_wp w1 w2 u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIM_LATTICE_WP_REGULAR_0) THEN
  REWRITE_TAC[LIM_AT] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
  REWRITE_TAC[REAL_LT_01; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
    MATCH_MP PERIOD_LATTICE_DISCRETE) THEN
  EXISTS_TAC `min (min d1 r) (min (&1) (inv(abs B + &1)))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_01; REAL_LT_INV_EQ;
               REAL_ARITH `&0 < abs B + &1`] THEN
  X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u - l IN period_lattice w1 w2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `lattice_wp w1 w2 u = lattice_wp w1 w2 (u - l)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u - l:complex`; `l:complex`]
      LATTICE_WP_PERIODIC) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `u - l + l:complex = u`];
    ALL_TAC] THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `u - l:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0] THEN
  SUBGOAL_THEN `abs B + &1 < norm(inv((u - l:complex) pow 2))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LT_RINV THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ; COMPLEX_SUB_0] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `norm(u - l:complex) * &1` THEN ASM_SMT_TAC[REAL_POW_2;
      REAL_LE_LMUL; NORM_POS_LE];
    CONV_TAC NORM_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Where V stays off the lattice, the pair (wp o V, wp' o V) and a pair      *)
(* (X,Y) with X' = Y V', Y' = (6 X^2 - g2 / 2) V' agree everywhere if they   *)
(* agree at one point: the differences solve a linear system.                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LIFT_LOCAL = prove
 (`!(w1:complex) (w2:complex) (t:complex->bool)
    (X:complex->complex) (Y:complex->complex) (V:complex->complex)
    (z0:complex).
        lattice_basis w1 w2 /\ open t /\ connected t /\
        X holomorphic_on t /\ Y holomorphic_on t /\ V holomorphic_on t /\
        (!z. z IN t ==> ~(V z IN period_lattice w1 w2)) /\
        (!z. z IN t
             ==> complex_derivative X z = Y z * complex_derivative V z /\
                 complex_derivative Y z =
                 (Cx(&6) * X z pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
                 complex_derivative V z) /\
        z0 IN t /\
        X z0 = lattice_wp w1 w2 (V z0) /\
        Y z0 = lattice_wp_deriv w1 w2 (V z0)
        ==> !z. z IN t
                ==> X z = lattice_wp w1 w2 (V z) /\
                    Y z = lattice_wp_deriv w1 w2 (V z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN t
        ==> (V has_complex_derivative complex_derivative V z) (at z) /\
            (X has_complex_derivative Y z * complex_derivative V z) (at z) /\
            (Y has_complex_derivative
             (Cx(&6) * X z pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
             complex_derivative V z) (at z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
     HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN t
        ==> ((\z. lattice_wp w1 w2 (V z)) has_complex_derivative
             lattice_wp_deriv w1 w2 (V z) * complex_derivative V z) (at z) /\
            ((\z. lattice_wp_deriv w1 w2 (V z)) has_complex_derivative
             (Cx(&6) * lattice_wp w1 w2 (V z) pow 2 -
              lattice_g2 w1 w2 / Cx(&2)) *
             complex_derivative V z) (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM o_DEF] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
    ASM_SIMP_TAC[LATTICE_WP_DERIVATIVE; LATTICE_WP_SECOND_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. lattice_wp w1 w2 (V z)) holomorphic_on t /\
    (\z. lattice_wp_deriv w1 w2 (V z)) holomorphic_on t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`t:complex->bool`; `\z:complex. Cx(&0)`;
    `complex_derivative (V:complex->complex)`;
    `\z:complex. Cx(&6) * complex_derivative V z *
                 (lattice_wp w1 w2 (V z) + X z)`;
    `\z:complex. Cx(&0)`;
    `\z:complex. lattice_wp w1 w2 (V z) - X z`;
    `\z:complex. lattice_wp_deriv w1 w2 (V z) - Y z`; `z0:complex`]
   HOLOMORPHIC_LINEAR_SYSTEM_ZERO) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL; HOLOMORPHIC_ON_CONST] THEN
  ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[COMPLEX_SUB_0] THEN MESON_TAC[]] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; HOLOMORPHIC_ON_MUL;
               HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST;
               ETA_AX] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THENL
   [MP_TAC(ISPECL
     [`\z:complex. lattice_wp w1 w2 (V z)`;
      `lattice_wp_deriv w1 w2 (V z) * complex_derivative V (z:complex)`;
      `X:complex->complex`; `Y z * complex_derivative V (z:complex)`;
      `at (z:complex)`] HAS_COMPLEX_DERIVATIVE_SUB);
    MP_TAC(ISPECL
     [`\z:complex. lattice_wp_deriv w1 w2 (V z)`;
      `(Cx(&6) * lattice_wp w1 w2 (V z) pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
       complex_derivative V (z:complex)`;
      `Y:complex->complex`;
      `(Cx(&6) * X z pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
       complex_derivative V (z:complex)`;
      `at (z:complex)`] HAS_COMPLEX_DERIVATIVE_SUB)] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The same on any connected open set, without the assumption that V stays   *)
(* off the lattice: a point where V meets the lattice has a neighbourhood    *)
(* without points of agreement, because wp has a pole there.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LIFT_INITIAL_VALUE = prove
 (`!(w1:complex) (w2:complex) (s:complex->bool)
    (X:complex->complex) (Y:complex->complex) (V:complex->complex)
    (z0:complex).
        lattice_basis w1 w2 /\ open s /\ connected s /\
        X holomorphic_on s /\ Y holomorphic_on s /\ V holomorphic_on s /\
        (!z. z IN s
             ==> complex_derivative X z = Y z * complex_derivative V z /\
                 complex_derivative Y z =
                 (Cx(&6) * X z pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
                 complex_derivative V z) /\
        z0 IN s /\ ~(V z0 IN period_lattice w1 w2) /\
        X z0 = lattice_wp w1 w2 (V z0) /\
        Y z0 = lattice_wp_deriv w1 w2 (V z0)
        ==> !z. z IN s
                ==> ~(V z IN period_lattice w1 w2) /\
                    X z = lattice_wp w1 w2 (V z) /\
                    Y z = lattice_wp_deriv w1 w2 (V z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. ~(V z IN period_lattice w1 w2) /\
                 X z = lattice_wp w1 w2 (V z) /\
                 Y z = lattice_wp_deriv w1 w2 (V z)`;
    `s:complex->bool`] CONNECTED_INDUCTION_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(V:complex->complex) a IN period_lattice w1 w2` THENL
   [MP_TAC(ISPECL
     [`w1:complex`; `w2:complex`; `(V:complex->complex) a`;
      `norm((X:complex->complex) a) + &1`] LATTICE_WP_POLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pole"))) THEN
    SUBGOAL_THEN
     `(X:complex->complex) continuous at a /\
      (V:complex->complex) continuous at a`
    MP_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
                    CONTINUOUS_ON_EQ_CONTINUOUS_AT];
      ALL_TAC] THEN
    REWRITE_TAC[continuous_at] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o SPEC `&1`) (MP_TAC o SPEC `d:real`)) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cV"))) THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cX"))) THEN
    UNDISCH_TAC `open(s:complex->bool)` THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ball(a:complex,min d1 (min d2 d3))` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL; REAL_LT_MIN] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_SUBSET THEN REWRITE_TAC[OPEN_BALL] THEN
      TRANS_TAC SUBSET_TRANS `ball(a:complex,d3)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THEN
    REMOVE_THEN "pole" (MP_TAC o SPEC `(V:complex->complex) x`) THEN
    REMOVE_THEN "cV" (MP_TAC o SPEC `x:complex`) THEN
    REMOVE_THEN "cX" (MP_TAC o SPEC `x:complex`) THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN REWRITE_TAC[dist] THEN
    DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~((V:complex->complex) x = V a)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
    UNDISCH_TAC
     `norm(lattice_wp w1 w2 ((V:complex->complex) x) -
           (X:complex->complex) a) < &1` THEN
    CONV_TAC NORM_ARITH;
    MP_TAC(ISPECL
     [`V:complex->complex`; `s:complex->bool`;
      `(:complex) DIFF period_lattice w1 w2`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; GSYM closed;
      CLOSED_PERIOD_LATTICE; OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; SUBSET] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ball(a:complex,r)` THEN
    ASM_SIMP_TAC[CENTRE_IN_BALL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_SUBSET THEN ASM_SIMP_TAC[OPEN_BALL; SUBSET];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`w1:complex`; `w2:complex`; `ball(a:complex,r)`;
      `X:complex->complex`; `Y:complex->complex`; `V:complex->complex`;
      `x:complex`] LATTICE_WP_LIFT_LOCAL) THEN
    ASM_SMT_TAC[OPEN_BALL; CONNECTED_BALL; HOLOMORPHIC_ON_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting theorem: a holomorphic map (X,Y) of a connected open set into *)
(* the cubic y^2 = 4 x^3 - g2 x - g3 with X' = Y U', Y' = (6 X^2 - g2 / 2)   *)
(* U' is z |-> (wp(U z + c), wp'(U z + c)) for a constant c.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LIFT = prove
 (`!(w1:complex) (w2:complex) (s:complex->bool)
    (X:complex->complex) (Y:complex->complex) (U:complex->complex).
        lattice_basis w1 w2 /\ open s /\ connected s /\
        X holomorphic_on s /\ Y holomorphic_on s /\ U holomorphic_on s /\
        (!z. z IN s
             ==> Y z pow 2 =
                 Cx(&4) * X z pow 3 - lattice_g2 w1 w2 * X z -
                 lattice_g3 w1 w2) /\
        (!z. z IN s
             ==> complex_derivative X z = Y z * complex_derivative U z /\
                 complex_derivative Y z =
                 (Cx(&6) * X z pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
                 complex_derivative U z)
        ==> ?c:complex.
                !z. z IN s
                    ==> ~(U z + c IN period_lattice w1 w2) /\
                        X z = lattice_wp w1 w2 (U z + c) /\
                        Y z = lattice_wp_deriv w1 w2 (U z + c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:complex->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z0:complex` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`; `(X:complex->complex) z0`;
    `(Y:complex->complex) z0`] LATTICE_WP_UNIFORMIZATION) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c0 - (U:complex->complex) z0` THEN
  MATCH_MP_TAC LATTICE_WP_LIFT_INITIAL_VALUE THEN EXISTS_TAC `z0:complex` THEN
  ASM_SIMP_TAC[COMPLEX_RING `u + (c - u):complex = c`; HOLOMORPHIC_ON_ADD;
    HOLOMORPHIC_ON_CONST; COMPLEX_DERIVATIVE_ADD; COMPLEX_DERIVATIVE_CONST;
    COMPLEX_ADD_RID; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]);;

(* ------------------------------------------------------------------------- *)
(* When Y has no zero, the second differential equation follows from the     *)
(* first by differentiating the equation of the cubic.                       *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LIFT_NONZERO = prove
 (`!(w1:complex) (w2:complex) (s:complex->bool)
    (X:complex->complex) (Y:complex->complex) (U:complex->complex).
        lattice_basis w1 w2 /\ open s /\ connected s /\
        X holomorphic_on s /\ Y holomorphic_on s /\ U holomorphic_on s /\
        (!z. z IN s
             ==> Y z pow 2 =
                 Cx(&4) * X z pow 3 - lattice_g2 w1 w2 * X z -
                 lattice_g3 w1 w2) /\
        (!z. z IN s ==> ~(Y z = Cx(&0))) /\
        (!z. z IN s
             ==> complex_derivative X z = Y z * complex_derivative U z)
        ==> ?c:complex.
                !z. z IN s
                    ==> ~(U z + c IN period_lattice w1 w2) /\
                        X z = lattice_wp w1 w2 (U z + c) /\
                        Y z = lattice_wp_deriv w1 w2 (U z + c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LATTICE_WP_LIFT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(X has_complex_derivative Y z * complex_derivative U z) (at z) /\
    (Y has_complex_derivative complex_derivative Y z) (at z)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
     HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Y z * complex_derivative Y z =
    (Cx(&12) * X z pow 2 - lattice_g2 w1 w2) *
    Y z * complex_derivative U (z:complex)`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\w:complex. (Y:complex->complex) w pow 2`; `z:complex`] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`Y:complex->complex`; `complex_derivative Y (z:complex)`;
        `z:complex`; `2`] HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
      ASM_SMT_TAC[COMPLEX_POW_1];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\w:complex. Cx(&4) * X w pow 3 - lattice_g2 w1 w2 * X w -
                     lattice_g3 w1 w2`;
        `s:complex->bool`] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(\w:complex. Cx(&4) * X w pow 3 - lattice_g2 w1 w2 * X w -
                     lattice_g3 w1 w2) =
        (\x. Cx(&4) * x pow 3 - lattice_g2 w1 w2 * x - lattice_g3 w1 w2) o
        (X:complex->complex)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
      COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC COMPLEX_RING];
    SUBGOAL_THEN `~((Y:complex->complex) z = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[]; CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Normalization: if along some net U tends to 0 and X to infinity, then the *)
(* constant is a period (otherwise wp would be bounded near it), and it can  *)
(* be dropped.                                                               *)
(* ------------------------------------------------------------------------- *)

let LATTICE_WP_LIFT_NORMALIZED = prove
 (`!(w1:complex) (w2:complex) (s:complex->bool)
    (X:complex->complex) (Y:complex->complex) (U:complex->complex)
    (net:(complex)net).
        lattice_basis w1 w2 /\ open s /\ connected s /\
        X holomorphic_on s /\ Y holomorphic_on s /\ U holomorphic_on s /\
        (!z. z IN s
             ==> Y z pow 2 =
                 Cx(&4) * X z pow 3 - lattice_g2 w1 w2 * X z -
                 lattice_g3 w1 w2) /\
        (!z. z IN s ==> ~(Y z = Cx(&0))) /\
        (!z. z IN s
             ==> complex_derivative X z = Y z * complex_derivative U z) /\
        ~(trivial_limit net) /\ eventually (\z. z IN s) net /\
        (U --> Cx(&0)) net /\
        (!B:real. eventually (\z. B <= norm(X z)) net)
        ==> !z. z IN s
                ==> ~(U z IN period_lattice w1 w2) /\
                    X z = lattice_wp w1 w2 (U z) /\
                    Y z = lattice_wp_deriv w1 w2 (U z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LATTICE_WP_LIFT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "lift")) THEN
  SUBGOAL_THEN `c IN period_lattice w1 w2` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w1:complex`; `w2:complex`; `c:complex`]
      LATTICE_WP_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT) THEN
    REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
    SUBGOAL_THEN
     `?z:complex. z IN s /\ dist((U:complex->complex) z,Cx(&0)) < d /\
                  norm(lattice_wp w1 w2 c) + &1 <=
                  norm((X:complex->complex) z)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`net:(complex)net`;
        `\z:complex. z IN s /\ dist((U:complex->complex) z,Cx(&0)) < d /\
                     norm(lattice_wp w1 w2 c) + &1 <=
                     norm((X:complex->complex) z)`] EVENTUALLY_HAPPENS) THEN
      ASM_REWRITE_TAC[EVENTUALLY_AND] THEN ASM_SMT_TAC[tendsto];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "lift" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "cont" (MP_TAC o SPEC `(U:complex->complex) z + c`) THEN
    UNDISCH_TAC
     `norm(lattice_wp w1 w2 c) + &1 <= norm((X:complex->complex) z)` THEN
    UNDISCH_TAC `dist((U:complex->complex) z,Cx(&0)) < d` THEN
    ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO;
                    COMPLEX_RING `(u + c) - c:complex = u`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  ASM_SMT_TAC[PERIOD_LATTICE_ADD_EQ; LATTICE_WP_PERIODIC;
    LATTICE_WP_DERIV_PERIODIC]);;
