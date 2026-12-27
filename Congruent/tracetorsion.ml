(* ========================================================================= *)
(* From the relation between the twisted traces to torsion: the point of the *)
(* curve A : y^2 = x^3 + 4 x that belongs to an algebraic combination of     *)
(* traces of the completed zeta function has finite order.                   *)
(*                                                                           *)
(* Notation (Congruent/modparam.ml, uniformization.ml, heegnertraces.ml).    *)
(* A = curve_a32; P = x032_point is the modular parametrization of A by      *)
(* X_0(32); u = tyz_eichler is the uniformizing parameter, so that P(z) is   *)
(* the point of A with the Weierstrass parameter u(z) for the lattice        *)
(* Lambda = Z[i] a32_omega (X032_UNIFORMIZATION); Zs = tyz_zeta_hat is the   *)
(* function zeta_hat(-u(z)), zeta_hat the completed zeta function of Lambda  *)
(* (Modular/weierstrass_zeta_hat.ml); t(d,h) = heegner_twisted_trace d0 r d  *)
(* h is the twisted trace of Zs over the classes modulo Gamma_0(32) of the   *)
(* forms Q = (a,b,c) of discriminant -d0 d with 32 | a and b = +-r h         *)
(* (mod 64), and Y(d,h) = heegner_twisted_point d0 r d h                     *)
(* (Congruent/heegnersums32.ml) is the sum of chi(Q) P(z_Q) over the classes *)
(* with b = r h (mod 64), z_Q the root of Q and chi the genus character      *)
(* form_genus_character d0.                                                  *)
(*                                                                           *)
(* The relation. For squarefree d0 = 7 (mod 8) and r^2 = -d0 (mod 128) the   *)
(* traces t(d,h) are the coefficients of a weakly holomorphic vector valued  *)
(* modular form of weight 3/2 for the Weil representation of Z/64, with the  *)
(* principal part +-i sqrt(d0) e(-d0 z / 128): the modularity of the twisted *)
(* traces (HEEGNER_TRACE_FORM of Congruent/heegnertraceform.ml). So          *)
(* TUNNELL_TRACE_RELATION of Congruent/traceidentity.ml applies to the       *)
(* coefficients t:                                                           *)
(*                                                                           *)
(*   HEEGNER_TRACE_RELATION                                                  *)
(*     for d1 = 1 (mod 8) and h^2 = d1 (mod 128):                            *)
(*       8 chi4(h) t(d1,h) - (3 T + 2 e) t(1,1) + (T - 2 e) t(9,3)           *)
(*         = b i sqrt(d0)                                                    *)
(*     with T = tunnell_sum d1 and integers e and b.                         *)
(*                                                                           *)
(* Algebraic points.                                                         *)
(*                                                                           *)
(*   X032_POINT_QUADRATIC_ALGEBRAIC                                          *)
(*     the coordinates of P(z) are algebraic numbers at every point z of the *)
(*     upper half-plane that is a root of a quadratic equation with integer  *)
(*     coefficients: the theta coordinates s and t are algebraic there       *)
(*     (FERMAT_THETA_QUADRATIC_INTEGRAL of Modular/singular_moduli.ml).      *)
(*                                                                           *)
(* The transcendence step, for any lattice L with algebraic invariants g2    *)
(* and g3. Let a(i) and b(i) be points off L at which wp is algebraic, n(i)  *)
(* integers (i in a finite set), and S = sum n(i) (a(i) - b(i)).             *)
(*                                                                           *)
(*   TTOR_ZETA_HAT_TRACE_TORSION                                             *)
(*     if sum n(i) (zeta_hat(a(i)) - zeta_hat(b(i))) is an algebraic number  *)
(*     and S is a real multiple of a period l <> 0, then m S is a period for *)
(*     some m <> 0.                                                          *)
(*                                                                           *)
(* This is the theorem on the multipliers of elliptic functions of the third *)
(* kind (WEIERSTRASS_THIRD_KIND_TORSION of Baker/weierstrass_third_kind.ml)  *)
(* for the function exp(c u) prod sigma(u - a(i))^n(i) sigma(u - b(i))^-n(i) *)
(* with c = s2 S + (pi / area) cnj(S): by LATTICE_ZETA_HAT_VSUM the number   *)
(* c - sum n(i) (zeta(a(i)) - zeta(b(i))) is minus the trace of zeta_hat,    *)
(* and the multiplier of the period l is exp(c l - eta(l) S) =               *)
(* exp((pi / area) (cnj(S) l - cnj(l) S)) = 1 (LATTICE_ETA_CANONICAL): the   *)
(* constant s2 cancels. On the side of the curve of L:                       *)
(*                                                                           *)
(*   TTOR_LATTICE_CURVE_POINT_VSUM, TTOR_LATTICE_CURVE_POINT_SUB             *)
(*     the point with the parameter sum n(i) a(i) is the sum of the n(i)     *)
(*     times the points with the parameters a(i), and the parameter u - v    *)
(*     gives the difference of the points (the parametrization is a          *)
(*     homomorphism: LATTICE_CURVE_EPIMORPHISM)                              *)
(*   TTOR_LATTICE_CURVE_POINT_TORSION                                        *)
(*     if m u is a period for some m <> 0, the point with the parameter u    *)
(*     has finite order.                                                     *)
(*                                                                           *)
(* The curve A. Its lattice Lambda is stable under complex conjugation,      *)
(* P(-cnj z) = cnj(P(z)), u(-cnj z) = cnj(u(z)), and l = (1 + i) a32_omega   *)
(* is a period with cnj(l) = -l (TTOR_A32_PERIOD, TTOR_X032_PARAMETERS). For *)
(* points z(i) of the upper half-plane and a(i) = u(z(i)), b(i) = cnj(a(i))  *)
(* the sum S is purely imaginary, as l is. Hence                             *)
(*                                                                           *)
(*   X032_TRACE_TORSION                                                      *)
(*     if the first coordinates of the points P(z(i)) are algebraic and      *)
(*     sum n(i) (Zs(z(i)) - Zs(-cnj z(i))) is an algebraic number, then the  *)
(*     point sum n(i) (P(z(i)) - cnj(P(z(i)))) of A has finite order         *)
(*   TTOR_X032_TRACE_TORSION_SUMS                                            *)
(*     the same for a combination sum_j k(j) (sum over i in s(j) of          *)
(*     m(j,i) (Zs(z(j,i)) - Zs(-cnj z(j,i)))) of sums over a finite family   *)
(*     of finite sets and the point sum_j k(j) (Y(j) - cnj(Y(j))),           *)
(*     Y(j) = sum over i in s(j) of m(j,i) P(z(j,i)).                        *)
(*                                                                           *)
(* The Heegner divisors.                                                     *)
(*                                                                           *)
(*   HEEGNER_TWISTED_TRACE_CLASSES                                           *)
(*     t(d,h) is the sum over the classes c of the forms of discriminant     *)
(*     -d0 d with b = r h (mod 64) of chi(Q) (Zs(z_Q) - Zs(-cnj z_Q)), Q the *)
(*     form CHOICE c of the class, z_Q its root and chi the genus character  *)
(*     form_genus_character d0 (HEEGNER_CLASS_SUM_FLIP: the forms with       *)
(*     b = -r h (mod 64) are the forms (a,-b,c), with the roots -cnj z_Q)    *)
(*   HEEGNER_TWISTED_POINT_TORSION                                           *)
(*     for d0, r, d1 as above, h^2 = d1 (mod 128) and h = 1 (mod 4) there is *)
(*     an integer e for which the point                                      *)
(*       8 (Y(d1,h) - cnj Y(d1,h)) - (3 T + 2 e) (Y(1,1) - cnj Y(1,1))       *)
(*         + (T - 2 e) (Y(9,3) - cnj Y(9,3))                                 *)
(*     of A has finite order.                                                *)
(*                                                                           *)
(* For the last theorem the three sets of classes form a family indexed by   *)
(* 0, 1, 2; the roots of the forms are quadratic points, so the points are   *)
(* algebraic; and the combination of the traces is b i sqrt(d0) by the       *)
(* relation. (The sets of classes need not be disjoint for this, so the      *)
(* hypotheses d1 <> 1 and d1 <> 9 of the statement are not used.)            *)
(*                                                                           *)
(* Sources: J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and    *)
(* harmonic weak Maass forms" (algebraic coefficients and the vanishing of   *)
(* Heegner divisors in the Jacobian, by the transcendence of periods of      *)
(* differentials of the third kind); C. Alfes, M. Griffin, K. Ono and        *)
(* L. Rolen, "Weierstrass mock modular forms and elliptic curves" (the       *)
(* function zeta_hat o F and its traces); M. Waldschmidt, "Elliptic          *)
(* functions and transcendence" (the functions of the third kind, with the   *)
(* criterion of Schneider and Lang); B. Gross, W. Kohnen and D. Zagier,      *)
(* "Heegner points and derivatives of L-series. II" (the Heegner divisors of *)
(* level N).                                                                 *)
(* ========================================================================= *)

needs "Congruent/heegnertraceform.ml";;
needs "Modular/singular_moduli.ml";;
needs "Baker/weierstrass_third_kind.ml";;
needs "Congruent/heegnertraces.ml";;
needs "Congruent/traceidentity.ml";;
needs "Congruent/heegnersums32.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The relation between the twisted traces: they are the coefficients of a   *)
(* form of weight 3/2 with the principal part +-i sqrt(d0) e(-d0 z / 128),   *)
(* to which the trace identity applies.                                      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TRACE_RELATION = prove
 (`!d0 r d1 h.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\
        (d1 == 1) (mod 8) /\ (h pow 2 == &d1) (mod &128)
        ==> ?e b. integer e /\ integer b /\
                  Cx(&8) * dirichlet_chi4 h *
                  heegner_twisted_trace d0 r d1 h -
                  Cx(&3 * real_of_int(tunnell_sum d1) + &2 * e) *
                  heegner_twisted_trace d0 r 1 (&1) +
                  Cx(real_of_int(tunnell_sum d1) - &2 * e) *
                  heegner_twisted_trace d0 r 9 (&3) =
                  Cx b * ii * Cx(sqrt(&d0))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_TRACE_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int->complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `d1:num` TUNNELL_TRACE_RELATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`d0:num`; `r:int`; `f:int->complex->complex`;
    `heegner_twisted_trace d0 r`; `h:int`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tunnell_trace_form];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic numbers: complex conjugates, the numbers b i sqrt(n) with an    *)
(* integer b, and halves of algebraic integers.                              *)
(* ------------------------------------------------------------------------- *)

let TTOR_ALGEBRAIC_NUMBER_CNJ = prove
 (`!z. algebraic_number z ==> algebraic_number(cnj z)`,
  GEN_TAC THEN REWRITE_TAC[ALGEBRAIC_NUMBER_EXPLICIT] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `cnj`) THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG; CNJ_MUL; CNJ_CX; CNJ_POW]);;

let TTOR_ALGEBRAIC_II_SQRT = prove
 (`!b n. integer b ==> algebraic_number(Cx b * ii * Cx(sqrt(&n)))`,
  ASM_SMT_TAC[ALGEBRAIC_NUMBER_MUL; ALGEBRAIC_NUMBER_CX_INTEGER;
    ALGEBRAIC_NUMBER_CX_SQRT; ALGEBRAIC_INTEGER_II;
    ALGEBRAIC_INTEGER_IMP_ALGEBRAIC_NUMBER]);;

let TTOR_ALGEBRAIC_HALF = prove
 (`!z. algebraic_integer(Cx(&2) * z) ==> algebraic_number z`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ALGEBRAIC_INTEGER_IMP_ALGEBRAIC_NUMBER) THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] ALGEBRAIC_NUMBER_DIV)) THEN
  REWRITE_TAC[ALGEBRAIC_NUMBER_CX_NUM] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The points of the parametrization at the imaginary quadratic points.      *)
(* ------------------------------------------------------------------------- *)

let X032_POINT_QUADRATIC_ALGEBRAIC = prove
 (`!z (a:int) (b:int) (c:int).
        z IN upper_halfplane /\ ~(a = &0) /\
        Cx(real_of_int a) * z pow 2 + Cx(real_of_int b) * z +
        Cx(real_of_int c) = Cx(&0)
        ==> ?x y. x032_point z = SOME(x,y) /\
                  algebraic_number x /\ algebraic_number y`,
  ASM_SMT_TAC[FERMAT_THETA_QUADRATIC_INTEGRAL; TTOR_ALGEBRAIC_HALF; x032_point;
    ALGEBRAIC_NUMBER_MUL; ALGEBRAIC_NUMBER_CX_NUM; ALGEBRAIC_NUMBER_DIV;
    ALGEBRAIC_NUMBER_SUB; ALGEBRAIC_NUMBER_POW]);;

(* ------------------------------------------------------------------------- *)
(* Sums over s CROSS (:bool): a pair (i,T) stands for the point a(i) with    *)
(* the multiplicity n(i) and (i,F) for the point b(i) with the multiplicity  *)
(* -n(i), so that a sum of the n(i) (f(a(i)) - f(b(i))) is one sum over a    *)
(* divisor of degree 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let TTOR_VSUM_BOOL = prove
 (`!f:bool->real^N. vsum (:bool) f = f T + f F`,
  GEN_TAC THEN SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC TAUT;
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY; VECTOR_ADD_RID]]);;

let TTOR_ISUM_BOOL = prove
 (`!f:bool->int. isum (:bool) f = f T + f F`,
  GEN_TAC THEN SUBGOAL_THEN `(:bool) = {T,F}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC TAUT;
    SIMP_TAC[ISUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY; INT_ADD_RID]]);;

let TTOR_VSUM_CROSS_BOOL = prove
 (`!(s:A->bool) (f:A#bool->real^N).
        FINITE s
        ==> vsum (s CROSS (:bool)) f = vsum s (\i. f(i,T) + f(i,F))`,
  SIMP_TAC[VSUM_CROSS; FINITE_BOOL; TTOR_VSUM_BOOL]);;

let TTOR_ISUM_CROSS_BOOL = prove
 (`!(s:A->bool) (f:A#bool->int).
        FINITE s
        ==> isum (s CROSS (:bool)) f = isum s (\i. f(i,T) + f(i,F))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:A->bool`; `\i:A. (:bool)`;
    `\(i:A) (b:bool). (f:A#bool->int)(i,b)`] ISUM_ISUM_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; TTOR_ISUM_BOOL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TTOR_VSUM_DIFFERENCE = prove
 (`!(s:A->bool) a b n.
      FINITE s
      ==> (!f:complex->complex.
             vsum (s CROSS (:bool))
                  (\p. Cx(real_of_int
                           (if SND p then n(FST p) else --(n(FST p)))) *
                       f(if SND p then a(FST p) else b(FST p))) =
             vsum s (\i. Cx(real_of_int(n i)) * (f(a i) - f(b i)))) /\
          vsum (s CROSS (:bool))
               (\p. Cx(real_of_int
                        (if SND p then n(FST p) else --(n(FST p)))) *
                    (if SND p then a(FST p) else b(FST p))) =
          vsum s (\i. Cx(real_of_int(n i)) * (a i - b i)) /\
          isum (s CROSS (:bool))
               (\p. if SND p then n(FST p) else --(n(FST p))) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TTOR_VSUM_CROSS_BOOL; TTOR_ISUM_CROSS_BOOL; INT_ADD_RINV;
    ISUM_0; int_neg_th; CX_NEG] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The transcendence step for a lattice with algebraic invariants: an        *)
(* algebraic trace of the completed zeta function over a divisor             *)
(* sum n(i) ((a(i)) - (b(i))) with algebraic points, whose sum S in the      *)
(* complex plane is a real multiple of a nonzero period, forces S into the   *)
(* rational span of the lattice.                                             *)
(* ------------------------------------------------------------------------- *)

let TTOR_ZETA_HAT_TRACE_TORSION = prove
 (`!w1 w2 (s:A->bool) a b n l.
        lattice_basis w1 w2 /\
        algebraic_number(lattice_g2 w1 w2) /\
        algebraic_number(lattice_g3 w1 w2) /\
        FINITE s /\
        (!i. i IN s
             ==> ~(a i IN period_lattice w1 w2) /\
                 ~(b i IN period_lattice w1 w2) /\
                 algebraic_number(lattice_wp w1 w2 (a i)) /\
                 algebraic_number(lattice_wp w1 w2 (b i))) /\
        algebraic_number
         (vsum s (\i. Cx(real_of_int(n i)) *
                      (lattice_zeta_hat w1 w2 (a i) -
                       lattice_zeta_hat w1 w2 (b i)))) /\
        l IN period_lattice w1 w2 /\ ~(l = Cx(&0)) /\
        real(vsum s (\i. Cx(real_of_int(n i)) * (a i - b i)) / l)
        ==> ?m. ~(m = 0) /\
                Cx(&m) * vsum s (\i. Cx(real_of_int(n i)) * (a i - b i))
                IN period_lattice w1 w2`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = vsum s (\i:A. Cx(real_of_int(n i)) * (a i - b i))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cnj S * l = cnj l * S` ASSUME_TAC THENL
   [UNDISCH_TAC `real(S / l)` THEN REWRITE_TAC[REAL_CNJ; CNJ_DIV] THEN
    SUBGOAL_THEN `~(cnj l = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(l = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`; `(s:A->bool) CROSS (:bool)`;
    `\p:A#bool. if SND p then (a:A->complex)(FST p) else b(FST p)`;
    `\p:A#bool. if SND p then (n:A->int)(FST p) else --(n(FST p))`;
    `lattice_s2 w1 w2 * S + Cx(pi / abs(Im(cnj w1 * w2))) * cnj S`;
    `l:complex`] WEIERSTRASS_THIRD_KIND_TORSION) THEN
  MP_TAC(ISPECL
   [`w1:complex`; `w2:complex`; `(s:A->bool) CROSS (:bool)`;
    `\p:A#bool. if SND p then (a:A->complex)(FST p) else b(FST p)`;
    `\p:A#bool. if SND p then (n:A->int)(FST p) else --(n(FST p))`]
   LATTICE_ZETA_HAT_VSUM) THEN
  ASM_SIMP_TAC[TTOR_VSUM_DIFFERENCE; FINITE_CROSS; FINITE_BOOL] THEN
  DISCH_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FORALL_BOOL_THM];
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (COMPLEX_RING
     `x = y - c ==> c - y:complex = --x`)) THEN
    ASM_SIMP_TAC[algebraic_number_neg];
    SUBGOAL_THEN
     `(lattice_s2 w1 w2 * S + Cx(pi / abs(Im(cnj w1 * w2))) * cnj S) * l -
      lattice_eta w1 w2 l * S = Cx(&0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LATTICE_ETA_CANONICAL] THEN
      UNDISCH_TAC `cnj S * l = cnj l * S` THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CEXP_0; ALGEBRAIC_NUMBER_CX_NUM]]]);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass parametrization of the curve of a lattice on differences  *)
(* and on integral combinations of parameters; a parameter in the rational   *)
(* span of the lattice gives a point of finite order.                        *)
(* ------------------------------------------------------------------------- *)

let TTOR_LATTICE_CURVE_POINT_SUB = prove
 (`!w1 w2 u v.
        lattice_basis w1 w2
        ==> lattice_curve_point w1 w2 (u - v) =
            group_div (ec_group(lattice_curve w1 w2))
                      (lattice_curve_point w1 w2 u)
                      (lattice_curve_point w1 w2 v)`,
  SIMP_TAC[group_div; ECW_GROUP; complex_sub; LATTICE_CURVE_POINT_ADD;
           LATTICE_CURVE_POINT_NEG]);;

let TTOR_LATTICE_CURVE_POINT_VSUM = prove
 (`!w1 w2 (s:A->bool) a n.
        lattice_basis w1 w2 /\ FINITE s
        ==> lattice_curve_point w1 w2
              (vsum s (\i. Cx(real_of_int(n i)) * a i)) =
            group_sum (ec_group(lattice_curve w1 w2)) s
              (\i. group_zpow (ec_group(lattice_curve w1 w2))
                     (lattice_curve_point w1 w2 (a i)) (n i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LATTICE_CURVE_EPIMORPHISM) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ring_additive_group complex_ring`; `ec_group(lattice_curve w1 w2)`;
    `lattice_curve_point w1 w2`; `s:A->bool`;
    `\i:A. Cx(real_of_int(n i)) * a i`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
               IN_UNIV; GROUP_SUM_RING_ADDITIVE_GROUP; COMPLEX_RING_SUM] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; o_THM; GROUP_HOMOMORPHISM_ZPOW;
    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; GROUP_ZPOW_RING_ADDITIVE_GROUP;
    COMPLEX_RING_OF_INT]);;

let TTOR_LATTICE_CURVE_POINT_TORSION = prove
 (`!w1 w2 u m.
        lattice_basis w1 w2 /\ ~(m = 0) /\
        Cx(&m) * u IN period_lattice w1 w2
        ==> ~(group_element_order (ec_group(lattice_curve w1 w2))
                (lattice_curve_point w1 w2 u) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0; LATTICE_CURVE_POINT] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LATTICE_CURVE_EPIMORPHISM) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:complex`; `m:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV;
    COMPLEX_RING_OF_NUM; ECW_GROUP; ECW_POINT_EQ_NONE]);;

(* ------------------------------------------------------------------------- *)
(* The curve A. The period l = (1 + i) a32_omega = i tyz_period is purely    *)
(* imaginary. For z in the upper half-plane the point P(z) has the parameter *)
(* u(z), its complex conjugate P(-cnj z) has the parameter cnj(u(z)), and    *)
(* Zs(z) = -zeta_hat(u(z)), Zs(-cnj z) = -zeta_hat(cnj(u(z))).               *)
(* ------------------------------------------------------------------------- *)

let TTOR_A32_PERIOD = prove
 (`ii * a32_omega + a32_omega IN
   period_lattice (ii * a32_omega) a32_omega /\
   ~(ii * a32_omega + a32_omega = Cx(&0)) /\
   cnj(ii * a32_omega + a32_omega) = --(ii * a32_omega + a32_omega)`,
  SIMP_TAC[PERIOD_LATTICE_ADD; PERIOD_LATTICE_BASIS; CNJ_ADD; CNJ_MUL; CNJ_II;
    HTRACE_A32_OMEGA_CNJ] THEN
  MP_TAC UNIF32_A32_OMEGA_NZ THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_FIELD);;

let TTOR_X032_PARAMETERS = prove
 (`!z. z IN upper_halfplane
       ==> ~(tyz_eichler z IN period_lattice (ii * a32_omega) a32_omega) /\
           ~(cnj(tyz_eichler z) IN
             period_lattice (ii * a32_omega) a32_omega) /\
           x032_point z =
           lattice_curve_point (ii * a32_omega) a32_omega (tyz_eichler z) /\
           ec_map cnj (x032_point z) =
           lattice_curve_point (ii * a32_omega) a32_omega
                               (cnj(tyz_eichler z)) /\
           tyz_zeta_hat z =
           --(lattice_zeta_hat (ii * a32_omega) a32_omega (tyz_eichler z)) /\
           tyz_zeta_hat(--cnj z) =
           --(lattice_zeta_hat (ii * a32_omega) a32_omega
                               (cnj(tyz_eichler z)))`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; X032_UNIFORMIZATION_WP;
    TYZ_EICHLER_CNJ; X032_UNIFORMIZATION;
    X032_POINT_CNJ; tyz_zeta_hat; HTRACE_EICHLER; LATTICE_ZETA_HAT_NEG;
    A32_LATTICE]);;

let TTOR_X032_WP = prove
 (`!z x y.
        z IN upper_halfplane /\ x032_point z = SOME(x,y)
        ==> lattice_wp (ii * a32_omega) a32_omega (tyz_eichler z) = x /\
            lattice_wp (ii * a32_omega) a32_omega (cnj(tyz_eichler z)) =
            cnj x`,
  ASM_SMT_TAC[TTOR_X032_PARAMETERS; ec_map; lattice_curve_point]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for the curve A: a divisor sum n(i) ((z(i)) - (-cnj z(i))) on *)
(* the upper half-plane with algebraic points P(z(i)) and an algebraic trace *)
(* of Zs is mapped to a point of finite order of A.                          *)
(* ------------------------------------------------------------------------- *)

let X032_TRACE_TORSION = prove
 (`!(s:A->bool) z n.
        FINITE s /\
        (!i. i IN s
             ==> z i IN upper_halfplane /\
                 ?x y. x032_point(z i) = SOME(x,y) /\ algebraic_number x) /\
        algebraic_number
         (vsum s (\i. Cx(real_of_int(n i)) *
                      (tyz_zeta_hat(z i) - tyz_zeta_hat(--cnj(z i)))))
        ==> ~(group_element_order (ec_group curve_a32)
               (group_sum (ec_group curve_a32) s
                  (\i. group_zpow (ec_group curve_a32)
                         (group_div (ec_group curve_a32)
                            (x032_point(z i)) (ec_map cnj (x032_point(z i))))
                         (n i))) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ii * a32_omega`; `a32_omega`; `s:A->bool`;
    `\i:A. tyz_eichler(z i)`; `\i:A. cnj(tyz_eichler(z i))`; `n:A->int`;
    `ii * a32_omega + a32_omega`] TTOR_ZETA_HAT_TRACE_TORSION) THEN
  ASM_REWRITE_TAC[A32_LATTICE; TTOR_A32_PERIOD] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[algebraic_number_neg; ALGEBRAIC_NUMBER_CX_NUM];
      REWRITE_TAC[ALGEBRAIC_NUMBER_CX_NUM];
      ASM_SMT_TAC[TTOR_X032_WP; TTOR_X032_PARAMETERS;
        TTOR_ALGEBRAIC_NUMBER_CNJ];
      SUBGOAL_THEN
       `vsum s
         (\i:A. Cx(real_of_int(n i)) *
                (lattice_zeta_hat (ii * a32_omega) a32_omega
                                  (tyz_eichler(z i)) -
                 lattice_zeta_hat (ii * a32_omega) a32_omega
                                  (cnj(tyz_eichler(z i))))) =
        --(vsum s
            (\i. Cx(real_of_int(n i)) *
                 (tyz_zeta_hat(z i) - tyz_zeta_hat(--cnj(z i)))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM VSUM_NEG] THEN MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `i:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:A`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        ASM_SIMP_TAC[TTOR_X032_PARAMETERS] THEN CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[algebraic_number_neg]];
      REWRITE_TAC[REAL_CNJ; CNJ_DIV; TTOR_A32_PERIOD] THEN
      SUBGOAL_THEN
       `cnj(vsum s
             (\i:A. Cx(real_of_int(n i)) *
                    (tyz_eichler(z i) - cnj(tyz_eichler(z i))))) =
        --(vsum s
            (\i. Cx(real_of_int(n i)) *
                 (tyz_eichler(z i) - cnj(tyz_eichler(z i)))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[CNJ_VSUM; GSYM VSUM_NEG] THEN
        MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC[CNJ_MUL; CNJ_SUB; CNJ_CX; CNJ_CNJ] THEN
        REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        MP_TAC(CONJUNCT1(CONJUNCT2 TTOR_A32_PERIOD)) THEN
        CONV_TAC COMPLEX_FIELD]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_sum (ec_group curve_a32) s
     (\i:A. group_zpow (ec_group curve_a32)
             (group_div (ec_group curve_a32)
                (x032_point(z i)) (ec_map cnj (x032_point(z i))))
             (n i)) =
    lattice_curve_point (ii * a32_omega) a32_omega
     (vsum s (\i. Cx(real_of_int(n i)) *
                  (tyz_eichler(z i) - cnj(tyz_eichler(z i)))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TTOR_LATTICE_CURVE_POINT_VSUM; A32_LATTICE;
      TTOR_LATTICE_CURVE_POINT_SUB; TTOR_X032_PARAMETERS];
    ASM_SMT_TAC[TTOR_LATTICE_CURVE_POINT_TORSION; A32_LATTICE]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over a family of sets indexed by a set t: the sum over the pairs     *)
(* (j,i) with j in t and i in s(j) is the iterated sum.                      *)
(* ------------------------------------------------------------------------- *)

let TTOR_VSUM_SIGMA = prove
 (`!(t:B->bool) (s:B->A->bool) (f:B#A->real^N).
        FINITE t /\ (!j. j IN t ==> FINITE(s j))
        ==> vsum {j,i | j IN t /\ i IN s j} f =
            vsum t (\j. vsum (s j) (\i. f(j,i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:B->bool`; `s:B->A->bool`; `\(j:B) (i:A). (f:B#A->real^N)(j,i)`]
   VSUM_VSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TTOR_GROUP_SUM_SIGMA = prove
 (`!G (t:J->bool) (s:J->K->bool) (f:J#K->A).
        abelian_group G /\ FINITE t /\ (!j. j IN t ==> FINITE(s j)) /\
        (!j i. j IN t /\ i IN s j ==> f(j,i) IN group_carrier G)
        ==> group_sum G {j,i | j IN t /\ i IN s j} f =
            group_sum G t (\j. group_sum G (s j) (\i. f(j,i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `t:J->bool`; `s:J->K->bool`;
    `\(j:J) (i:K). (f:J#K->A)(j,i)`]
   ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism f of abelian groups on a combination of elements:          *)
(* sum (m(i) k) f(a(i)) = k f(sum m(i) a(i)).                                *)
(* ------------------------------------------------------------------------- *)

let TTOR_GROUP_SUM_HOMOMORPHISM_ZPOW = prove
 (`!G H (f:A->B) (s:K->bool) a m k.
        abelian_group G /\ abelian_group H /\ group_homomorphism(G,H) f /\
        FINITE s /\ (!i. i IN s ==> a i IN group_carrier G)
        ==> group_sum H s (\i. group_zpow H (f(a i)) (m i * k)) =
            group_zpow H (f(group_sum G s (\i. group_zpow G (a i) (m i)))) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> (f:A->B) y IN group_carrier H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `f:A->B`; `s:K->bool`;
    `\i:K. group_zpow G (a i:A) (m i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`H:B group`; `s:K->bool`;
    `(f:A->B) o (\i:K. group_zpow G (a i) (m i))`; `k:int`]
   ABELIAN_GROUP_SUM_ZPOW) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_THM; GROUP_ZPOW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[GROUP_SUM_EQ;
    GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism p |-> p - cnj(p) of the group of A, and the points P(z)  *)
(* as elements of that group.                                                *)
(* ------------------------------------------------------------------------- *)

let TTOR_A32_DIV_CNJ = prove
 (`group_homomorphism (ec_group curve_a32,ec_group curve_a32)
     (\p. group_div (ec_group curve_a32) p (ec_map cnj p))`,
  MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_DIV_APPLY THEN
  REWRITE_TAC[CURVE_A32_GROUP; CURVE_A32_CNJ; ETA_AX]);;

let TTOR_A32_DIV_CNJ_CARRIER = prove
 (`!p. p IN group_carrier(ec_group curve_a32)
       ==> group_div (ec_group curve_a32) p (ec_map cnj p) IN
           group_carrier(ec_group curve_a32)`,
  MP_TAC TTOR_A32_DIV_CNJ THEN
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let TTOR_X032_POINT_CARRIER = prove
 (`!z. z IN upper_halfplane
       ==> x032_point z IN group_carrier(ec_group curve_a32)`,
  ASM_SMT_TAC[X064_PSI_CURVE; CURVE_A32_GROUP; IN]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a combination of sums over a finite family of finite      *)
(* sets: if sum_j k(j) (sum over i in s(j) of m(j,i) (Zs(z(j,i)) -           *)
(* Zs(-cnj z(j,i)))) is algebraic, the point sum_j k(j) (Y(j) - cnj(Y(j)))   *)
(* has finite order, Y(j) the sum over i in s(j) of m(j,i) P(z(j,i)).        *)
(* ------------------------------------------------------------------------- *)

let TTOR_X032_TRACE_TORSION_SUMS = prove
 (`!(t:B->bool) (s:B->A->bool) z m k.
        FINITE t /\ (!j. j IN t ==> FINITE(s j)) /\
        (!j i. j IN t /\ i IN s j
               ==> z j i IN upper_halfplane /\
                   ?x y. x032_point(z j i) = SOME(x,y) /\
                         algebraic_number x) /\
        algebraic_number
         (vsum t
           (\j. Cx(real_of_int(k j)) *
                vsum (s j)
                 (\i. Cx(real_of_int(m j i)) *
                      (tyz_zeta_hat(z j i) - tyz_zeta_hat(--cnj(z j i))))))
        ==> ~(group_element_order (ec_group curve_a32)
               (group_sum (ec_group curve_a32) t
                 (\j. group_zpow (ec_group curve_a32)
                       (group_div (ec_group curve_a32)
                         (group_sum (ec_group curve_a32) (s j)
                           (\i. group_zpow (ec_group curve_a32)
                                  (x032_point(z j i)) (m j i)))
                         (ec_map cnj
                           (group_sum (ec_group curve_a32) (s j)
                             (\i. group_zpow (ec_group curve_a32)
                                    (x032_point(z j i)) (m j i)))))
                       (k j))) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{j,i | j IN t /\ i IN (s:B->A->bool) j}`;
    `\p:B#A. (z:B->A->complex) (FST p) (SND p)`;
    `\p:B#A. (m:B->A->int) (FST p) (SND p) * k(FST p)`]
   X032_TRACE_TORSION) THEN
  ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
    TTOR_VSUM_SIGMA] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check ((=) `algebraic_number` o fst o strip_comb o
      concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[int_mul_th; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TTOR_GROUP_SUM_SIGMA o lhand o snd) THEN
  ASM_REWRITE_TAC[CONJUNCT1 CURVE_A32_GROUP] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW; TTOR_A32_DIV_CNJ_CARRIER; TTOR_X032_POINT_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ec_group curve_a32`; `ec_group curve_a32`;
    `\p. group_div (ec_group curve_a32) p (ec_map cnj p)`;
    `(s:B->A->bool) j`; `\i:A. x032_point((z:B->A->complex) j i)`;
    `(m:B->A->int) j`; `(k:B->int) j`]
   TTOR_GROUP_SUM_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[TTOR_A32_DIV_CNJ; CONJUNCT1 CURVE_A32_GROUP;
    TTOR_X032_POINT_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The classes of forms of level 32: the twisted trace as one sum over the   *)
(* classes with b = r h (mod 64); the roots of the forms are quadratic       *)
(* points, so the points P at them are algebraic.                            *)
(* ------------------------------------------------------------------------- *)

let TTOR_DISCRIMINANT_NEG = prove
 (`!d0 d. ODD d0 /\ ~(d = 0) ==> --(&d0 * &d):int < &0`,
  ASM_SMT_TAC[INT_OF_NUM_MUL]);;

let HEEGNER_TWISTED_TRACE_CLASSES = prove
 (`!d0 r d h.
        ODD d0 /\ squarefree d0 /\ ~(d = 0)
        ==> heegner_twisted_trace d0 r d h =
            vsum (heegner_classes 32 (--(&d0 * &d)) (r * h))
                 (\c. Cx(real_of_int(form_genus_character d0 (CHOICE c))) *
                      (tyz_zeta_hat(form_root(CHOICE c)) -
                       tyz_zeta_hat(--cnj(form_root(CHOICE c)))))`,
  ASM_SIMP_TAC[heegner_twisted_trace; TTOR_DISCRIMINANT_NEG;
    HEEGNER_CLASS_SUM_FLIP; TYZ_ZETA_HAT_INVARIANT; ARITH_EQ;
    heegner_class_sum; VSUM_SUB; HEEGNER_CLASSES_FINITE;
    COMPLEX_SUB_LDISTRIB]);;

let TTOR_CLASS_ROOT = prove
 (`!M D b0 c.
        D < &0 /\ c IN heegner_classes M D b0
        ==> form_root(CHOICE c) IN upper_halfplane /\
            ?x y. x032_point(form_root(CHOICE c)) = SOME(x,y) /\
                  algebraic_number x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       MP_TAC(MATCH_MP HTRACE_CHOICE th)) THEN
  SPEC_TAC(`CHOICE(c:int#int#int->bool)`,`q:int#int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_HEEGNER_FORMS] THEN
  ASM_SMT_TAC[FORM_ROOT; X032_POINT_QUADRATIC_ALGEBRAIC]);;

let TTOR_TWISTED_POINT_CARRIER = prove
 (`!d0 r d h. heegner_twisted_point d0 r d h IN
              group_carrier(ec_group curve_a32)`,
  REWRITE_TAC[heegner_twisted_point; GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Sums of three terms.                                                      *)
(* ------------------------------------------------------------------------- *)

let TTOR_VSUM_3 = prove
 (`!f:num->real^N. vsum {0,1,2} f = f 0 + f 1 + f 2`,
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; VECTOR_ADD_RID]);;

let TTOR_GROUP_SUM_3 = prove
 (`!G (f:num->A).
        abelian_group G /\
        f 0 IN group_carrier G /\ f 1 IN group_carrier G /\
        f 2 IN group_carrier G
        ==> group_sum G {0,1,2} f =
            group_mul G (f 0) (group_mul G (f 1) (f 2))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_INSERT;
               FINITE_EMPTY] THEN
  ASM_SMT_TAC[GROUP_SUM_CLAUSES_EXISTS;
    GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The point of the divisor 8 Z(d1,h) - (3 T + 2 e) Z(1,1) + (T - 2 e)       *)
(* Z(9,3), where Z(d,h) is the sum of chi(Q) ((z_Q) - (-cnj z_Q)) over the   *)
(* classes of the forms of discriminant -d0 d with b = r h (mod 64): its     *)
(* trace of Zs is b i sqrt(d0) by the relation, an algebraic number, so its  *)
(* image in A has finite order. The three sets of classes are taken as a     *)
(* family indexed by 0, 1, 2.                                                *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWISTED_POINT_TORSION = prove
 (`!d0 r d1 h.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\
        (d1 == 1) (mod 8) /\ ~(d1 = 1) /\ ~(d1 = 9) /\
        (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)
        ==> ?e. ~(group_element_order (ec_group curve_a32)
                   (group_mul (ec_group curve_a32)
                     (group_zpow (ec_group curve_a32)
                       (group_div (ec_group curve_a32)
                         (heegner_twisted_point d0 r d1 h)
                         (ec_map cnj (heegner_twisted_point d0 r d1 h)))
                       (&8))
                     (group_mul (ec_group curve_a32)
                       (group_zpow (ec_group curve_a32)
                         (group_div (ec_group curve_a32)
                           (heegner_twisted_point d0 r 1 (&1))
                           (ec_map cnj (heegner_twisted_point d0 r 1 (&1))))
                         (--(&3 * tunnell_sum d1 + &2 * e)))
                       (group_zpow (ec_group curve_a32)
                         (group_div (ec_group curve_a32)
                           (heegner_twisted_point d0 r 9 (&3))
                           (ec_map cnj (heegner_twisted_point d0 r 9 (&3))))
                         (tunnell_sum d1 - &2 * e)))) = 0)`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_TRACE_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `int_of_real e` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP HTRACE_7_MOD_8) THEN
  SUBGOAL_THEN `dirichlet_chi4 h = Cx(&1)` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[dirichlet_chi4]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ~((if j = 0 then d1 else if j = 1 then 1 else 9) = 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{0,1,2}`;
    `\j. heegner_classes 32
           (--(&d0 * &(if j = 0 then d1 else if j = 1 then 1 else 9)))
           (r * (if j = 0 then h else if j = 1 then &1 else &3))`;
    `\(j:num) (c:int#int#int->bool). form_root(CHOICE c)`;
    `\(j:num) (c:int#int#int->bool). form_genus_character d0 (CHOICE c)`;
    `\j. if j = 0 then &8
         else if j = 1 then --(&3 * tunnell_sum d1 + &2 * int_of_real e)
         else tunnell_sum d1 - &2 * int_of_real e`]
   TTOR_X032_TRACE_TORSION_SUMS) THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; GSYM heegner_twisted_point] THEN
  ASM_SIMP_TAC[HEEGNER_CLASSES_FINITE; TTOR_DISCRIMINANT_NEG; ARITH_EQ;
               GSYM HEEGNER_TWISTED_TRACE_CLASSES; TTOR_VSUM_3;
               TTOR_GROUP_SUM_3; CONJUNCT1 CURVE_A32_GROUP; GROUP_ZPOW;
               TTOR_A32_DIV_CNJ_CARRIER; TTOR_TWISTED_POINT_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TTOR_CLASS_ROOT; TTOR_DISCRIMINANT_NEG];
    MP_TAC(SPECL [`b:real`; `d0:num`] TTOR_ALGEBRAIC_II_SQRT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[int_add_th; int_sub_th; int_mul_th; int_neg_th; int_of_num_th;
      REAL_OF_INT_OF_REAL; CX_NEG] THEN
    CONV_TAC COMPLEX_RING]);;
