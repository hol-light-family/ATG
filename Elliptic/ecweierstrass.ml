(* ========================================================================= *)
(* The Weierstrass parametrization of a complex elliptic curve as a          *)
(* homomorphism of groups.                                                   *)
(*                                                                           *)
(* For a lattice with basis w1, w2, the functions wp, wp' and the invariants *)
(* g2, g3 of Modular/weierstrass.ml:                                         *)
(*                                                                           *)
(*   lattice_curve w1 w2          the curve y^2 = x^3 - (g2 / 4) x - g3 / 4  *)
(*                                over the complex numbers, in the form of   *)
(*                                Elliptic/ecgroup.ml                        *)
(*   lattice_curve_point w1 w2 u  the point (wp u, wp' u / 2) of that curve, *)
(*                                and the point at infinity for u in the     *)
(*                                lattice                                    *)
(*                                                                           *)
(* The substitution y -> 2 y takes the cubic y^2 = 4 x^3 - g2 x - g3 of the  *)
(* differential equation of wp to this curve, on which the invariant         *)
(* differential dx / (2 y) pulls back to du.                                 *)
(*                                                                           *)
(* The curve is nonsingular (LATTICE_CURVE_NONSINGULAR: its discriminant is  *)
(* g2^3 - 27 g3^2), and u |-> lattice_curve_point w1 w2 u is a homomorphism  *)
(* of the additive group of the complex numbers onto the group of the curve  *)
(* whose kernel is the lattice (LATTICE_CURVE_EPIMORPHISM), with the parts   *)
(* LATTICE_CURVE_POINT (the point is on the curve), LATTICE_CURVE_POINT_NEG, *)
(* LATTICE_CURVE_POINT_ADD (the addition theorem in the form of the chord    *)
(* and tangent law), LATTICE_CURVE_POINT_EQ (two parameters give the same    *)
(* point exactly when they differ by a lattice point) and                    *)
(* LATTICE_CURVE_POINT_ONTO (every point of the curve has a parameter).      *)
(*                                                                           *)
(* The proof of the addition theorem: for u, v, u + v and u - v off the      *)
(* lattice the first coordinate is the addition theorem of wp                *)
(* (LATTICE_WP_ADDITION of Modular/weierstrass_addition.ml), and the second  *)
(* is its derivative in u (ECW_WP_DERIV_ADDITION: the points with the        *)
(* parameters u, v and -(u + v) are collinear). The cases with u, v or       *)
(* u + v in the lattice are immediate. The remaining case, u - v in the      *)
(* lattice, is the duplication formula; it is reduced to the general case by *)
(* the group law of the curve and not by a passage to the limit: for a       *)
(* parameter w off countably many translates of the lattice,                 *)
(* 2 u = (u + w) + (u - w), and the point of u + w plus the point of u - w   *)
(* is twice the point of u because the group of the curve is abelian.        *)
(*                                                                           *)
(* Sources: Silverman, "The Arithmetic of Elliptic Curves", VI.3             *)
(* (Proposition 3.6); Whittaker and Watson, "A Course of Modern Analysis",   *)
(* 20.3 (the addition theorem of wp).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 26 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Multivariate/complex_ring.ml";;
needs "Modular/weierstrass_addition.ml";;
needs "Elliptic/ecgroup.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecweierstrass_iface = !the_interface;;
let ellport_ecweierstrass_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The curves y^2 = x^3 + a x + b over the complex numbers in complex        *)
(* arithmetic: the equation, the negative of a point, the sum of two points  *)
(* (the chord) and the discriminant -16 (4 a^3 + 27 b^2).                    *)
(* ------------------------------------------------------------------------- *)

let ECW_CURVE = prove
 (`!(a:complex) (b:complex) (x:complex) (y:complex).
        ec_curve (complex_ring,Cx(&0),Cx(&0),Cx(&0),a,b) (SOME(x,y)) <=>
        y pow 2 = x pow 3 + a * x + b`,
  REWRITE_TAC[ec_curve; COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; IN_UNIV] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let ECW_NEG = prove
 (`!(a:complex) (b:complex) (x:complex) (y:complex).
        ec_neg (complex_ring,Cx(&0),Cx(&0),Cx(&0),a,b) (SOME(x,y)) =
        SOME(x,--y)`,
  REWRITE_TAC[ec_neg; COMPLEX_RING_CLAUSES; option_INJ; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let ECW_ADD_CHORD = prove
 (`!(a:complex) (b:complex) (x1:complex) (y1:complex)
    (x2:complex) (y2:complex).
        ~(x1 = x2)
        ==> ec_add (complex_ring,Cx(&0),Cx(&0),Cx(&0),a,b)
                   (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(((y2 - y1) / (x2 - x1)) pow 2 - x1 - x2,
                 (y2 - y1) / (x2 - x1) *
                 (x1 - (((y2 - y1) / (x2 - x1)) pow 2 - x1 - x2)) - y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ec_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW; COMPLEX_RING_SUB;
              COMPLEX_RING_DIV; option_INJ; PAIR_EQ] THEN
  CONV_TAC COMPLEX_RING);;

let ECW_DISC = prove
 (`!(a:complex) (b:complex).
        ec_disc (complex_ring,Cx(&0),Cx(&0),Cx(&0),a,b) =
        --Cx(&16) * (Cx(&4) * a pow 3 + Cx(&27) * b pow 2)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; COMPLEX_RING_CLAUSES;
              COMPLEX_RING_POW; COMPLEX_RING_SUB; COMPLEX_RING_OF_NUM] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The curve of a lattice and the point with a given parameter.              *)
(* ------------------------------------------------------------------------- *)

let lattice_curve = new_definition
 `lattice_curve (w1:complex) (w2:complex) =
        (complex_ring,Cx(&0),Cx(&0),Cx(&0),
         --(lattice_g2 w1 w2) / Cx(&4),--(lattice_g3 w1 w2) / Cx(&4))`;;

let lattice_curve_point = new_definition
 `lattice_curve_point (w1:complex) (w2:complex) (u:complex) =
        if u IN period_lattice w1 w2 then NONE
        else SOME(lattice_wp w1 w2 u,lattice_wp_deriv w1 w2 u / Cx(&2))`;;

(* ------------------------------------------------------------------------- *)
(* The curve is nonsingular: its discriminant is g2^3 - 27 g3^2. So its      *)
(* group consists of all its points, with the chord and tangent law, and is  *)
(* abelian.                                                                  *)
(* ------------------------------------------------------------------------- *)

let LATTICE_CURVE_NONSINGULAR = prove
 (`!w1 w2:complex.
        lattice_basis w1 w2 ==> ec_nonsingular(lattice_curve w1 w2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP LATTICE_DISCRIMINANT_NZ) THEN
  REWRITE_TAC[lattice_curve; ec_nonsingular; ECW_DISC;
              COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_FIELD);;

let ECW_GROUP = prove
 (`!w1 w2:complex.
        lattice_basis w1 w2
        ==> group_carrier(ec_group(lattice_curve w1 w2)) =
            ec_curve(lattice_curve w1 w2) /\
            group_id(ec_group(lattice_curve w1 w2)) = NONE /\
            group_inv(ec_group(lattice_curve w1 w2)) =
            ec_neg(lattice_curve w1 w2) /\
            group_mul(ec_group(lattice_curve w1 w2)) =
            ec_add(lattice_curve w1 w2)`,
  ASM_SMT_TAC[LATTICE_CURVE_NONSINGULAR; lattice_curve; EC_GROUP;
    FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; FUN_EQ_THM;
    EC_POINTS_NONSINGULAR]);;

let ECW_ABELIAN_GROUP = prove
 (`!w1 w2:complex. abelian_group(ec_group(lattice_curve w1 w2))`,
  ASM_SMT_TAC[lattice_curve; ABELIAN_EC_GROUP; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES]);;

let ECW_ADD_NONE = prove
 (`!(w1:complex) (w2:complex) (p:(complex#complex)option).
        ec_add (lattice_curve w1 w2) NONE p = p /\
        ec_add (lattice_curve w1 w2) p NONE = p`,
  REWRITE_TAC[lattice_curve; ec_add]);;

(* ------------------------------------------------------------------------- *)
(* The point with the parameter u: it is on the curve (the differential      *)
(* equation of wp), it is the point at infinity exactly for u in the         *)
(* lattice, it depends only on u modulo the lattice, and the parameter -u    *)
(* gives the negative (wp is even and wp' is odd).                           *)
(* ------------------------------------------------------------------------- *)

let ECW_POINT_CURVE = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_basis w1 w2
        ==> ec_curve (lattice_curve w1 w2) (lattice_curve_point w1 w2 u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lattice_curve; lattice_curve_point] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ECW_CURVE] THENL
   [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let LATTICE_CURVE_POINT = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_basis w1 w2
        ==> lattice_curve_point w1 w2 u IN
            group_carrier(ec_group(lattice_curve w1 w2))`,
  SIMP_TAC[ECW_GROUP; IN; ECW_POINT_CURVE]);;

let ECW_POINT_EQ_NONE = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_curve_point w1 w2 u = NONE <=> u IN period_lattice w1 w2`,
  ASM_SMT_TAC[lattice_curve_point]);;

let ECW_POINT_PERIODIC = prove
 (`!(w1:complex) (w2:complex) (u:complex) (l:complex).
        lattice_basis w1 w2 /\ l IN period_lattice w1 w2
        ==> lattice_curve_point w1 w2 (u + l) = lattice_curve_point w1 w2 u`,
  ASM_SMT_TAC[lattice_curve_point; PERIOD_LATTICE_ADD_EQ; LATTICE_WP_PERIODIC;
    LATTICE_WP_DERIV_PERIODIC]);;

let LATTICE_CURVE_POINT_NEG = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_basis w1 w2
        ==> lattice_curve_point w1 w2 (--u) =
            ec_neg (lattice_curve w1 w2) (lattice_curve_point w1 w2 u)`,
  ASM_SMT_TAC[lattice_curve_point; lattice_curve; PERIOD_LATTICE_NEG; ec_neg;
    ECW_NEG; LATTICE_WP_NEG; LATTICE_WP_DERIV_NEG;
    complex_div; COMPLEX_MUL_LNEG]);;

let ECW_POINT_ADD_NEG = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_basis w1 w2
        ==> ec_add (lattice_curve w1 w2)
                   (lattice_curve_point w1 w2 u)
                   (ec_neg (lattice_curve w1 w2)
                           (lattice_curve_point w1 w2 u)) = NONE`,
  ASM_SMT_TAC[GROUP_MUL_RINV; LATTICE_CURVE_POINT; ECW_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The addition theorem of wp', for u, v, u + v and u - v off the lattice:   *)
(* wp'(u + v) = m (wp(u) - wp(u + v)) - wp'(u) with the slope                *)
(* m = (wp'(u) - wp'(v)) / (wp(u) - wp(v)), so that the points (wp, wp') of  *)
(* u, v and -(u + v) are on one line. It is the derivative in u of the       *)
(* addition theorem wp(u + v) = m^2 / 4 - wp(u) - wp(v): by                  *)
(* wp'' = 6 wp^2 - g2 / 2 and the cubic equation at u and at v,              *)
(* dm/du = 4 wp(u) + 2 wp(v) - m^2 / 2.                                      *)
(* ------------------------------------------------------------------------- *)

let ECW_WP_DERIV_ADDITION = prove
 (`!(w1:complex) (w2:complex) (u:complex) (v:complex).
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2) /\
        ~(u + v IN period_lattice w1 w2) /\ ~(u - v IN period_lattice w1 w2)
        ==> lattice_wp_deriv w1 w2 (u + v) =
            (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
            (lattice_wp w1 w2 u - lattice_wp w1 w2 v) *
            (lattice_wp w1 w2 u - lattice_wp w1 w2 (u + v)) -
            lattice_wp_deriv w1 w2 u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. &0 < d /\
        !x:complex.
            dist(x,u) < d
            ==> ~(x IN period_lattice w1 w2) /\
                ~(x + v IN period_lattice w1 w2) /\
                ~(x - v IN period_lattice w1 w2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t ->
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; t] LATTICE_NEAR_LEMMA))
     [`u:complex`; `u + v:complex`; `u - v:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d1 (min d2 d3)` THEN
    ASM_SIMP_TAC[REAL_LT_MIN;
      NORM_ARITH `dist(x + v:complex,u + v) = dist(x,u)`;
      NORM_ARITH `dist(x - v:complex,u - v) = dist(x,u)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_WP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. lattice_wp w1 w2 (x + v)) has_complex_derivative
     lattice_wp_deriv w1 w2 (u + v)) (at u) /\
    ((\x. ((lattice_wp_deriv w1 w2 x - lattice_wp_deriv w1 w2 v) /
           (lattice_wp w1 w2 x - lattice_wp w1 w2 v)) pow 2 / Cx(&4) -
          lattice_wp w1 w2 x - lattice_wp w1 w2 v)
     has_complex_derivative
     (Cx(&2) *
      ((lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) /
       (lattice_wp w1 w2 u - lattice_wp w1 w2 v)) pow (2 - 1) *
      ((Cx(&6) * lattice_wp w1 w2 u pow 2 - lattice_g2 w1 w2 / Cx(&2)) *
       (lattice_wp w1 w2 u - lattice_wp w1 w2 v) -
       (lattice_wp_deriv w1 w2 u - lattice_wp_deriv w1 w2 v) *
       lattice_wp_deriv w1 w2 u) /
      (lattice_wp w1 w2 u - lattice_wp w1 w2 v) pow 2) / Cx(&4) -
     lattice_wp_deriv w1 w2 u) (at u)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_SHIFT; LATTICE_WP_DERIVATIVE];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[ETA_AX; LATTICE_WP_DERIVATIVE]] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CDIV_AT THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DIV_AT THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_SUB_RZERO] THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB; HAS_COMPLEX_DERIVATIVE_CONST;
      ETA_AX; LATTICE_WP_SECOND_DERIVATIVE; LATTICE_WP_DERIVATIVE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`\x:complex. lattice_wp w1 w2 (x + v)`; `d:real`] o MATCH_MP
     (MESON[HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT]
       `(f has_complex_derivative f') (at x)
        ==> !g d. &0 < d /\ (!x'. dist(x',x) < d ==> f x' = g x')
                  ==> (g has_complex_derivative f') (at x)`)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LATTICE_WP_ADDITION];
    ALL_TAC] THEN
  UNDISCH_TAC
   `((\x. lattice_wp w1 w2 (x + v)) has_complex_derivative
     lattice_wp_deriv w1 w2 (u + v)) (at u)` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_SIMP_TAC[LATTICE_WP_ADDITION] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `v:complex`]
    LATTICE_WP_DIFFERENTIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)` THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The addition theorem on the curve. In the general case, u, v, u + v and   *)
(* u - v off the lattice, the two points have different first coordinates    *)
(* and their sum is given by the chord.                                      *)
(* ------------------------------------------------------------------------- *)

let ECW_POINT_ADD_GENERAL = prove
 (`!(w1:complex) (w2:complex) (u:complex) (v:complex).
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(v IN period_lattice w1 w2) /\
        ~(u + v IN period_lattice w1 w2) /\ ~(u - v IN period_lattice w1 w2)
        ==> lattice_curve_point w1 w2 (u + v) =
            ec_add (lattice_curve w1 w2)
                   (lattice_curve_point w1 w2 u)
                   (lattice_curve_point w1 w2 v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_WP_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[lattice_curve_point; lattice_curve; ECW_ADD_CHORD; option_INJ;
    PAIR_EQ; ECW_WP_DERIV_ADDITION; LATTICE_WP_ADDITION] THEN
  UNDISCH_TAC `~(lattice_wp w1 w2 u = lattice_wp w1 w2 v)` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Duplication. The lattice and its translates are countable, so there is a  *)
(* w with w, 2 w, u + w and u - w off the lattice; then                      *)
(* 2 u = (u + w) + (u - w), the general case applies three times, and        *)
(* (P + Q) + (P - Q) = P + P in the group of the curve.                      *)
(* ------------------------------------------------------------------------- *)

let ECW_GENERIC_POINT = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        ?w. ~(w IN period_lattice w1 w2) /\
            ~(w + w IN period_lattice w1 w2) /\
            ~(u + w IN period_lattice w1 w2) /\
            ~(u - w IN period_lattice w1 w2)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!s. ~((:complex) SUBSET s) /\ (!w. ~(w IN s) ==> P w) ==> ?w. P w`) THEN
  EXISTS_TAC
   `period_lattice w1 w2 UNION
    IMAGE (\l. l / Cx(&2)) (period_lattice w1 w2) UNION
    IMAGE (\l. l - u) (period_lattice w1 w2) UNION
    IMAGE (\l. u - l) (period_lattice w1 w2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[COUNTABLE_SUBSET; UNCOUNTABLE_EUCLIDEAN;
     COUNTABLE_UNION; COUNTABLE_IMAGE; COUNTABLE_PERIOD_LATTICE];
    REWRITE_TAC[IN_UNION; IN_IMAGE; DE_MORGAN_THM] THEN
    MESON_TAC[COMPLEX_FIELD `w = (w + w) / Cx(&2)`;
              COMPLEX_RING `(w:complex) = (u + w) - u`;
              COMPLEX_RING `(w:complex) = u - (u - w)`]]);;

let ECW_POINT_DOUBLE = prove
 (`!(w1:complex) (w2:complex) (u:complex).
        lattice_basis w1 w2 /\
        ~(u IN period_lattice w1 w2) /\ ~(u + u IN period_lattice w1 w2)
        ==> lattice_curve_point w1 w2 (u + u) =
            ec_add (lattice_curve w1 w2)
                   (lattice_curve_point w1 w2 u)
                   (lattice_curve_point w1 w2 u)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC
   (SPEC_ALL ECW_GENERIC_POINT) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u + w:complex`; `u - w:complex`]
    ECW_POINT_ADD_GENERAL) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`; `w:complex`]
    ECW_POINT_ADD_GENERAL) THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`; `--w:complex`]
    ECW_POINT_ADD_GENERAL) THEN
  ASM_SIMP_TAC[PERIOD_LATTICE_NEG; COMPLEX_RING `(u:complex) + --w = u - w /\
    (u:complex) - --w = u + w /\ ((u:complex) + w) + (u - w) = u + u /\
    ((u:complex) + w) - (u - w) = w + w`; LATTICE_CURVE_POINT_NEG] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`ec_group(lattice_curve w1 w2)`; `lattice_curve_point w1 w2 u`;
    `lattice_curve_point w1 w2 w`; `lattice_curve_point w1 w2 u`]
   ABELIAN_GROUP_MUL_CANCEL_LEMMA) THEN
  ASM_SIMP_TAC[ECW_ABELIAN_GROUP; LATTICE_CURVE_POINT; ECW_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The addition theorem in all cases: u or v in the lattice (one point is    *)
(* the point at infinity), u + v in the lattice (opposite points), u - v in  *)
(* the lattice (equal points: duplication), and the general case.            *)
(* ------------------------------------------------------------------------- *)

let LATTICE_CURVE_POINT_ADD = prove
 (`!(w1:complex) (w2:complex) (u:complex) (v:complex).
        lattice_basis w1 w2
        ==> lattice_curve_point w1 w2 (u + v) =
            ec_add (lattice_curve w1 w2)
                   (lattice_curve_point w1 w2 u)
                   (lattice_curve_point w1 w2 v)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `u IN period_lattice w1 w2` THENL
   [ASM_SMT_TAC[ECW_POINT_EQ_NONE; ECW_ADD_NONE; COMPLEX_ADD_SYM;
     ECW_POINT_PERIODIC];
    ALL_TAC] THEN
  ASM_CASES_TAC `v IN period_lattice w1 w2` THENL
   [ASM_SMT_TAC[ECW_POINT_EQ_NONE; ECW_ADD_NONE; ECW_POINT_PERIODIC];
    ALL_TAC] THEN
  ASM_CASES_TAC `u + v IN period_lattice w1 w2` THENL
   [SUBGOAL_THEN
     `lattice_curve_point w1 w2 (u + v) = NONE /\
      lattice_curve_point w1 w2 v =
      ec_neg (lattice_curve w1 w2) (lattice_curve_point w1 w2 u)`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [ASM_REWRITE_TAC[ECW_POINT_EQ_NONE] THEN
      MP_TAC(SPECL [`w1:complex`; `w2:complex`; `--u:complex`;
                    `u + v:complex`] ECW_POINT_PERIODIC) THEN
      ASM_SIMP_TAC[LATTICE_CURVE_POINT_NEG;
                   COMPLEX_RING `--u + u + v:complex = v`];
      ASM_SIMP_TAC[ECW_POINT_ADD_NEG]];
    ALL_TAC] THEN
  ASM_CASES_TAC `u - v IN period_lattice w1 w2` THENL
   [ALL_TAC; MATCH_MP_TAC ECW_POINT_ADD_GENERAL THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `lattice_curve_point w1 w2 v = lattice_curve_point w1 w2 u /\
    lattice_curve_point w1 w2 (u + v) = lattice_curve_point w1 w2 (u + u)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u:complex`;
                  `--(u - v):complex`] ECW_POINT_PERIODIC) THEN
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u + u:complex`;
                  `--(u - v):complex`] ECW_POINT_PERIODIC) THEN
    ASM_SIMP_TAC[COMPLEX_RING `(u:complex) + --(u - v) = v /\ ((u:complex) + u)
      + --(u - v) = u + v`; PERIOD_LATTICE_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC ECW_POINT_DOUBLE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `u + v:complex`;
                `u - v:complex`] PERIOD_LATTICE_ADD_EQ) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `((u:complex) + v) + u - v = u + u`]);;

(* ------------------------------------------------------------------------- *)
(* Two parameters give the same point exactly when they differ by a lattice  *)
(* point; every point of the curve has a parameter (wp takes every value,    *)
(* and the two points with a given first coordinate have the parameters z    *)
(* and -z); so the parametrization is an epimorphism of the complex numbers  *)
(* onto the group of the curve with the lattice as its kernel.               *)
(* ------------------------------------------------------------------------- *)

let LATTICE_CURVE_POINT_EQ = prove
 (`!(w1:complex) (w2:complex) (u:complex) (v:complex).
        lattice_basis w1 w2
        ==> (lattice_curve_point w1 w2 u = lattice_curve_point w1 w2 v <=>
             u - v IN period_lattice w1 w2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[ECW_POINT_EQ_NONE; complex_sub; LATTICE_CURVE_POINT_ADD;
     LATTICE_CURVE_POINT_NEG; ECW_POINT_ADD_NEG];
    MP_TAC(SPECL [`w1:complex`; `w2:complex`; `v:complex`; `u - v:complex`]
      ECW_POINT_PERIODIC) THEN
    ASM_REWRITE_TAC[COMPLEX_RING `(v:complex) + u - v = u`]]);;

let LATTICE_CURVE_POINT_ONTO = prove
 (`!(w1:complex) (w2:complex) (p:(complex#complex)option).
        lattice_basis w1 w2 /\ ec_curve (lattice_curve w1 w2) p
        ==> ?u:complex. lattice_curve_point w1 w2 u = p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`p:(complex#complex)option`,`p:(complex#complex)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; lattice_curve;
              ECW_CURVE] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `Cx(&0)` THEN
    REWRITE_TAC[ECW_POINT_EQ_NONE; PERIOD_LATTICE_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w1:complex`; `w2:complex`; `x:complex`; `Cx(&2) * y`]
    LATTICE_WP_UNIFORMIZATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[lattice_curve_point; option_INJ; PAIR_EQ] THEN
  CONV_TAC COMPLEX_FIELD);;

let LATTICE_CURVE_EPIMORPHISM = prove
 (`!w1 w2:complex.
        lattice_basis w1 w2
        ==> group_epimorphism
              (ring_additive_group complex_ring,
               ec_group(lattice_curve w1 w2))
              (lattice_curve_point w1 w2) /\
            group_kernel
              (ring_additive_group complex_ring,
               ec_group(lattice_curve w1 w2))
              (lattice_curve_point w1 w2) =
            period_lattice w1 w2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_epimorphism; group_homomorphism; group_kernel;
    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV; ECW_GROUP;
    LATTICE_CURVE_POINT_ADD; LATTICE_CURVE_POINT_NEG; ECW_POINT_EQ_NONE;
    PERIOD_LATTICE_0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EXTENSION; IN_IMAGE; IN_ELIM_THM;
              IN_UNIV; IN] THEN
  ASM_SIMP_TAC[ECW_POINT_CURVE] THEN
  ASM_MESON_TAC[ECW_POINT_CURVE; LATTICE_CURVE_POINT_ONTO]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecweierstrass_iface;;
type_invention_error := ellport_ecweierstrass_tie;;
