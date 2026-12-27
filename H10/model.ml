(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the model of the integers on the curve.   *)
(*                                                                           *)
(* E is the curve y^2 = x^3 - d^2 x over F = Q(sqrt 2), d = 75 - 53 sqrt 2   *)
(* (h10q_curve), and E(F) has rank one: h10_base is a point B such that      *)
(* m E(F) = Z B for some m > 0. Following M. Bhargava and A. Burungale, "A   *)
(* Diophantine definition of Z in Q" (sections 4 and 5), the integer n is    *)
(* represented by the point h10_pt n = [2 n] B; these points form the group  *)
(* Gamma. Over L = F(i) the curve has the automorphism iota(x,y) = (-x,i y), *)
(* and the auxiliary points are h10_aux (a,b) = [a] P0 + [b] iota(P0), with  *)
(* P0 = h10_pt 1 lifted to L (h10_lift). This file proves what the rest of   *)
(* the proof uses about these points, always in terms of the indices.        *)
(*                                                                           *)
(* - The group: n |-> h10_pt n is an injective homomorphism from Z to E(F)   *)
(*   (H10_PT_CLAUSES); Gamma = 2m E(F) (H10_PT_IMAGE,                        *)
(*   H10_PT_GAMMA), and P0 with 2m is again rank-one data (H10_PT_RANKDATA); *)
(*   every point of Gamma is the double of a point of E(F) (H10_PT_DOUBLE).  *)
(*                                                                           *)
(* - Heights: the height of the x-coordinate of h10_pt n is at least         *)
(*   c0 n^2 - C (H10_PT_HEIGHT_GROWTH), and the same bound holds for         *)
(*   2 log(4 H(x0) H(x1)), where x0 + x1 sqrt 2 is that coordinate and H is  *)
(*   the height of a rational number; this form holds for every n, the       *)
(*   point O included (H10_PT_COORD_HEIGHT, H10_PT_COORD_RATIONAL).          *)
(*                                                                           *)
(* - The lift to L is an injective homomorphism (H10_LIFT), and every        *)
(*   lifted point of Gamma is a double on E and, after the conjugation       *)
(*   sigma of L over Q(i), on the conjugate curve (H10_LIFT_HALF).           *)
(*                                                                           *)
(* - The auxiliary points: (a,b) |-> h10_aux (a,b) is injective and linear   *)
(*   over the Gaussian integers, with [a + b i] h10_aux (c,d) =              *)
(*   h10_aux ((a + b i)(c + d i)) (H10_AUX_EQ_NONE, HMD_AUX_ADD,             *)
(*   HMD_AUX_MUL, H10_AUX_ZPOW); they are the sums of a point of Gamma and   *)
(*   iota of a point of Gamma, and the lift of h10_pt n is h10_aux (n,0)     *)
(*   (H10_AUX_PT).                                                           *)
(*   The points sigma(P - U) of the conjugate curve, for P = h10_pt n and    *)
(*   U = h10_aux (a,b), are sigma(h10_aux (n - a,-b)) (H10_CPT_AUX,          *)
(*   H10_CPT_ZPOW). All these points lie on their curves (H10_AUX_CURVE)     *)
(*   and none of them has a zero coordinate (H10_AUX_NONZERO).               *)
(*                                                                           *)
(* - The nine test values of a triple of auxiliary points are elements of L  *)
(*   (H10_TVALS_CARRIER), and at every nonzero prime P of L the test value   *)
(*   1/x of one of these points lies in P exactly when the point reduces to  *)
(*   O, that is, lies in the kernel of reduction (H10_RHO_FILT).             *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 68 theorems of this file are kept.  *)

needs "Elliptic/gausslocal.ml";;
needs "H10/defs.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The base point and the group E(F).                                        *)
(* ------------------------------------------------------------------------- *)

let HMD_RANKDATA_EXISTS = prove
 (`?m P0. h10q_rankdata m P0`,
  ASM_SIMP_TAC[h10q_rankdata; h10q_curve; H10Q_RANK_ONE_GENERATOR]);;

let H10_BASE = prove
 (`?m. h10q_rankdata m h10_base`,
  ASM_SMT_TAC[h10_base; HMD_RANKDATA_EXISTS]);;

let H10Q_CURVE_GROUP = prove
 (`group_carrier(ec_group h10q_curve) = ec_curve h10q_curve /\
   group_id(ec_group h10q_curve) = NONE /\
   group_inv(ec_group h10q_curve) = ec_neg h10q_curve /\
   group_mul(ec_group h10q_curve) = ec_add h10q_curve /\
   abelian_group(ec_group h10q_curve)`,
  ASM_SMT_TAC[h10q_curve; SWH_GROUP; EC_GROUP; SQRT2_FIELD_NUMBER_FIELD;
    SWG_CARRIER]);;

let HMD_BASE = prove
 (`h10_base IN group_carrier(ec_group h10q_curve) /\
   (!n. group_zpow (ec_group h10q_curve) h10_base n = NONE <=> n = &0)`,
  ASM_SMT_TAC[H10_BASE; h10q_rankdata; GROUP_ZPOW_0; H10Q_CURVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The points h10_pt n: an injective homomorphism from the integers.         *)
(* ------------------------------------------------------------------------- *)

let HMD_PT_0 = prove
 (`h10_pt(&0) = NONE`,
  REWRITE_TAC[h10_pt; INT_MUL_RZERO; GROUP_ZPOW_0; H10Q_CURVE_GROUP]);;

let HMD_PT_ADD = prove
 (`!m n. h10_pt(m + n) = ec_add h10q_curve (h10_pt m) (h10_pt n)`,
  ASM_SMT_TAC[h10_pt; INT_ADD_LDISTRIB; GROUP_ZPOW_ADD; HMD_BASE;
    H10Q_CURVE_GROUP]);;

let HMD_PT_NEG = prove
 (`!n. h10_pt(--n) = ec_neg h10q_curve (h10_pt n)`,
  ASM_SMT_TAC[h10_pt; GROUP_ZPOW_NEG; HMD_BASE; H10Q_CURVE_GROUP]);;

let HMD_PT_SUB = prove
 (`!m n. h10_pt(m - n) =
         ec_add h10q_curve (h10_pt m) (ec_neg h10q_curve (h10_pt n))`,
  REWRITE_TAC[INT_SUB; HMD_PT_ADD; HMD_PT_NEG]);;

let HMD_PT_EQ_NONE = prove
 (`!n. h10_pt n = NONE <=> n = &0`,
  REWRITE_TAC[h10_pt; HMD_BASE; INT_ENTIRE] THEN
  CONV_TAC INT_REDUCE_CONV);;

let HMD_PT_CARRIER = prove
 (`!n. h10_pt n IN group_carrier(ec_group h10q_curve)`,
  SIMP_TAC[h10_pt; GROUP_ZPOW; HMD_BASE]);;

let HMD_PT_CURVE = prove
 (`!n. ec_curve h10q_curve (h10_pt n)`,
  MP_TAC HMD_PT_CARRIER THEN REWRITE_TAC[H10Q_CURVE_GROUP; IN]);;

let HMD_PT_EQ = prove
 (`!m n. h10_pt m = h10_pt n <=> m = n`,
  ASM_SMT_TAC[HMD_PT_EQ_NONE; HMD_PT_SUB]);;

let HMD_PT_ZPOW = prove
 (`!n k. group_zpow (ec_group h10q_curve) (h10_pt n) k = h10_pt(k * n)`,
  ASM_SMT_TAC[h10_pt; GROUP_ZPOW_MUL; HMD_BASE]);;

let HMD_PT_POW = prove
 (`!n k. group_pow (ec_group h10q_curve) (h10_pt n) k = h10_pt(&k * n)`,
  REWRITE_TAC[GSYM GROUP_NPOW; HMD_PT_ZPOW]);;

let HMD_PT_ZPOW_1 = prove
 (`!n. group_zpow (ec_group h10q_curve) (h10_pt(&1)) n = h10_pt n`,
  REWRITE_TAC[HMD_PT_ZPOW; INT_MUL_RID]);;

let H10_PT_CLAUSES = prove
 (`h10_pt(&0) = NONE /\
   (!m n. h10_pt(m + n) = ec_add h10q_curve (h10_pt m) (h10_pt n)) /\
   (!n. h10_pt(--n) = ec_neg h10q_curve (h10_pt n)) /\
   (!m n. h10_pt(m - n) =
          ec_add h10q_curve (h10_pt m) (ec_neg h10q_curve (h10_pt n))) /\
   (!m n. h10_pt m = h10_pt n <=> m = n) /\
   (!n. h10_pt n = NONE <=> n = &0) /\
   (!n. ec_curve h10q_curve (h10_pt n)) /\
   (!n. h10_pt n IN group_carrier(ec_group h10q_curve)) /\
   (!n k. group_zpow (ec_group h10q_curve) (h10_pt n) k = h10_pt(k * n)) /\
   (!n k. group_pow (ec_group h10q_curve) (h10_pt n) k = h10_pt(&k * n)) /\
   (!n. group_zpow (ec_group h10q_curve) (h10_pt(&1)) n = h10_pt n)`,
  REWRITE_TAC[HMD_PT_ADD; HMD_PT_NEG; HMD_PT_SUB; HMD_PT_EQ;
              HMD_PT_EQ_NONE; HMD_PT_CURVE; HMD_PT_CARRIER; HMD_PT_ZPOW;
              HMD_PT_POW; INT_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* An affine point of y^2 = x^3 + a x with x = 0 or y = 0 has order 2.       *)
(* ------------------------------------------------------------------------- *)

let EC_X3_AX_ZERO_COORD = prove
 (`!(f:A ring) a x y.
        field f /\ a IN ring_carrier f /\
        ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) (SOME(x,y)) /\
        (x = ring_0 f \/ y = ring_0 f)
        ==> ec_add(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
              (SOME(x,y)) (SOME(x,y)) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; EC_ADD_EQ_NONE] THEN
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Gamma = 2m E(F).                                                          *)
(* ------------------------------------------------------------------------- *)

let H10_PT_DOUBLE = prove
 (`!n. ?Q. ec_curve h10q_curve Q /\ h10_pt n = ec_add h10q_curve Q Q`,
  GEN_TAC THEN ASM_SMT_TAC[GROUP_ZPOW; HMD_BASE; H10Q_CURVE_GROUP; IN; h10_pt;
    GROUP_ZPOW_ADD]);;

let HMD_PT_SQUARE = prove
 (`!n. h10_pt n =
       group_pow (ec_group h10q_curve)
                 (group_zpow (ec_group h10q_curve) h10_base n) 2`,
  ASM_SMT_TAC[h10_pt; GROUP_NPOW; GROUP_ZPOW_MUL; HMD_BASE]);;

let H10_PT_IMAGE = prove
 (`!m. h10q_rankdata m h10_base
       ==> IMAGE h10_pt (:int) =
           IMAGE (\Q. group_pow (ec_group h10q_curve) Q (2 * m))
                 (group_carrier(ec_group h10q_curve))`,
  GEN_TAC THEN REWRITE_TAC[h10q_rankdata] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[HMD_PT_SQUARE;
    GROUP_POW_MUL]);;

let HMD_PT_ZPOW_ETA = prove
 (`group_zpow (ec_group h10q_curve) (h10_pt(&1)) = h10_pt`,
  REWRITE_TAC[FUN_EQ_THM; HMD_PT_ZPOW_1]);;

let H10_PT_RANKDATA = prove
 (`!m. h10q_rankdata m h10_base ==> h10q_rankdata (2 * m) (h10_pt(&1))`,
  ASM_SMT_TAC[H10_PT_IMAGE; h10q_rankdata; HMD_PT_CARRIER; HMD_PT_ZPOW_ETA;
    HMD_PT_EQ_NONE]);;

let H10_PT_GAMMA = prove
 (`?m. 0 < m /\
       !Q. (?n. Q = h10_pt n) <=>
           (?R. ec_curve h10q_curve R /\
                Q = group_pow (ec_group h10q_curve) R (2 * m))`,
  X_CHOOSE_TAC `m:num` H10_BASE THEN EXISTS_TAC `m:num` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP H10_PT_IMAGE) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [h10q_rankdata]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[EXTENSION; IN_IMAGE;
    IN_UNIV; H10Q_CURVE_GROUP; IN] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Heights of the points of Gamma.                                           *)
(* ------------------------------------------------------------------------- *)

let H10_PT_HEIGHT_GROWTH = prove
 (`?c0 C. &0 < c0 /\
          !n x y. h10_pt n = SOME(x,y)
                  ==> c0 * real_of_int n pow 2 - C <=
                      nf_height sqrt2_field x`,
  X_CHOOSE_THEN `m:num`
   (MP_TAC o MATCH_MP H10_CANHEIGHT_GROWTH o MATCH_MP H10_PT_RANKDATA)
   H10_BASE THEN
  REWRITE_TAC[HMD_PT_ZPOW_1]);;

let H10_PT_COORD_RATIONAL = prove
 (`(!Q. ec_curve h10q_curve Q
        ==> rational(h10_x0 Q) /\ rational(h10_x1 Q)) /\
   (!n. rational(h10_x0(h10_pt n)) /\ rational(h10_x1(h10_pt n))) /\
   (!n x y. h10_pt n = SOME(x,y)
            ==> x = (h10_x0(h10_pt n),h10_x1(h10_pt n))) /\
   (!n a b c d. h10_pt n = SOME((a,b),(c,d))
                ==> rational a /\ rational b /\ rational c /\ rational d)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; h10_x0; h10_x1;
      RATIONAL_NUM; h10q_curve; ec_curve; SQRT2_FIELD_CLAUSES];
    DISCH_TAC THEN ASM_SIMP_TAC[HMD_PT_CURVE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM; h10_x0; h10_x1];
      ASM_SMT_TAC[HMD_PT_CURVE; h10q_curve; ec_curve; SQRT2_FIELD_CLAUSES]]]);;

let HMD_RAT_HEIGHT_1 = prove
 (`rat_height(&1) = 1`,
  SIMP_TAC[GSYM LE_ANTISYM; RAT_HEIGHT_POS; RATIONAL_NUM] THEN
  MP_TAC(SPECL [`&1:int`; `&1:int`] RAT_HEIGHT_LE) THEN
  ASM_SMT_TAC[]);;

let HMD_LOG_NONNEG = prove
 (`!x y. rational x /\ rational y
         ==> (&1:real) <= &(rat_height x) /\ (&1:real) <= &(rat_height y) /\
             &0 <= &2 * log(&4 * &(rat_height x) * &(rat_height y))`,
  ASM_SMT_TAC[RAT_HEIGHT_POS; LOG_POS;
    REAL_OF_NUM_MUL; MULT_EQ_0]);;

let HMD_COORD_HEIGHT = prove
 (`!x y. ec_curve h10q_curve (SOME(x,y))
         ==> nf_height sqrt2_field x <=
             &2 * log(&4 * &(rat_height(h10_x0(SOME(x,y)))) *
                           &(rat_height(h10_x1(SOME(x,y)))))`,
  REWRITE_TAC[FORALL_PAIR_THM; h10_x0; h10_x1] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `c:real`; `d:real`] THEN
  REWRITE_TAC[h10q_curve; ec_curve; SQRT2_FIELD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `&1:real`] H10_HEIGHT_SQRT2) THEN
  ASM_SIMP_TAC[SIH_DIV_PAIR; RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ;
               REAL_DIV_1; HMD_RAT_HEIGHT_1; REAL_MUL_RID]);;

let H10_PT_COORD_HEIGHT = prove
 (`?c0 C. &0 < c0 /\
          !n. c0 * real_of_int n pow 2 - C <=
              &2 * log(&4 * &(rat_height(h10_x0(h10_pt n))) *
                            &(rat_height(h10_x1(h10_pt n))))`,
  X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
    H10_PT_HEIGHT_GROWTH THEN
  MAP_EVERY EXISTS_TAC [`c0:real`; `abs(C:real)`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:int` THEN ASM_CASES_TAC `h10_pt n = NONE` THENL
   [FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [HMD_PT_EQ_NONE]) THEN
    REWRITE_TAC[HMD_PT_0; h10_x0; h10_x1; int_of_num_th] THEN
    ASM_SMT_TAC[HMD_LOG_NONNEG; RATIONAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. h10_pt n = SOME(x:real#real,y:real#real)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(h10_pt n = NONE)` THEN
    SPEC_TAC(`h10_pt n`,`Q:((real#real)#(real#real))option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[HMD_PT_CURVE; HMD_COORD_HEIGHT]);;

(* ------------------------------------------------------------------------- *)
(* The lift of E(F) to E(L), and the conjugation sigma on the points over L. *)
(* ------------------------------------------------------------------------- *)

let HMD_LIFT_ETA = prove
 (`h10_lift = ec_map (\x:real#real. (x,((&0,&0):real#real)))`,
  REWRITE_TAC[FUN_EQ_THM; h10_lift]);;

let HMD_LIFT_HOM = prove
 (`group_homomorphism (ec_group h10q_curve,ec_group h10q_lcurve) h10_lift`,
  MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  REWRITE_TAC[HMD_LIFT_ETA; H10Q_LCURVE_EMBED]);;

let H10_LIFT = prove
 (`group_monomorphism (ec_group h10q_curve,ec_group h10q_lcurve) h10_lift /\
   h10_lift NONE = NONE /\
   (!x y. h10_lift(SOME(x,y)) = SOME((x,(&0,&0)),(y,(&0,&0)))) /\
   (!Q. h10_lift Q = NONE <=> Q = NONE) /\
   (!Q. ec_curve h10q_curve Q ==> ec_curve h10q_lcurve (h10_lift Q)) /\
   (!Q Q'. ec_curve h10q_curve Q /\ ec_curve h10q_curve Q'
           ==> h10_lift(ec_add h10q_curve Q Q') =
               ec_add h10q_lcurve (h10_lift Q) (h10_lift Q')) /\
   (!Q. ec_curve h10q_curve Q
        ==> h10_lift(ec_neg h10q_curve Q) =
            ec_neg h10q_lcurve (h10_lift Q)) /\
   (!Q. ec_map sqrt2i_sigma (h10_lift Q) =
        h10_lift(ec_map sqrt2_conj Q))`,
  MP_TAC HMD_LIFT_HOM THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; H10Q_CURVE_GROUP;
    H10Q_LCURVE_GROUP; IN] THEN STRIP_TAC THEN ASM_SIMP_TAC[HMD_LIFT_ETA;
    H10Q_LCURVE_EMBED; SWG_EC_MAP_EQ_NONE; ec_map] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; SQRT2I_SIGMA;
              sqrt2_conj; REAL_NEG_0]);;

let HMD_SIGMA = prove
 (`(!Q. ec_curve h10q_lcurve Q
        ==> ec_curve h10q_lccurve (ec_map sqrt2i_sigma Q)) /\
   (!Q Q'. ec_curve h10q_lcurve Q /\ ec_curve h10q_lcurve Q'
           ==> ec_map sqrt2i_sigma (ec_add h10q_lcurve Q Q') =
               ec_add h10q_lccurve (ec_map sqrt2i_sigma Q)
                                   (ec_map sqrt2i_sigma Q')) /\
   (!Q j. ec_curve h10q_lcurve Q
          ==> ec_map sqrt2i_sigma (group_zpow (ec_group h10q_lcurve) Q j) =
              group_zpow (ec_group h10q_lccurve) (ec_map sqrt2i_sigma Q) j)`,
  MP_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM
   (CONJUNCT1 H10Q_LCURVE_SIGMA)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) THEN MP_TAC th) THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; H10Q_LCURVE_GROUP;
    IN]);;

let HMD_DOUBLE = prove
 (`(!Q. ec_curve h10q_lcurve Q
        ==> ec_add h10q_lcurve Q Q =
            group_zpow (ec_group h10q_lcurve) Q (&2)) /\
   (!Q. ec_curve h10q_lccurve Q
        ==> ec_add h10q_lccurve Q Q =
            group_zpow (ec_group h10q_lccurve) Q (&2))`,
  ASM_SMT_TAC[GROUP_ZPOW_2; H10Q_LCURVE_GROUP; IN]);;

let H10_LIFT_HALF = prove
 (`!n. ?Q. ec_curve h10q_lcurve Q /\
           h10_lift(h10_pt n) = group_zpow (ec_group h10q_lcurve) Q (&2) /\
           ec_curve h10q_lccurve (ec_map sqrt2i_sigma Q) /\
           ec_map sqrt2i_sigma (h10_lift(h10_pt n)) =
           group_zpow (ec_group h10q_lccurve) (ec_map sqrt2i_sigma Q) (&2)`,
  ASM_SMT_TAC[H10_PT_DOUBLE; H10_LIFT; HMD_SIGMA; HMD_DOUBLE]);;

(* ------------------------------------------------------------------------- *)
(* The action of the Gaussian integers on the curve over L.                  *)
(* ------------------------------------------------------------------------- *)

let HMD_SHAPES = prove
 (`h10q_lcurve =
   (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field,((-- &11243,&7950),(&0,&0)),
    ring_0 sqrt2i_field) /\
   h10q_lccurve =
   (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field,((-- &11243,-- &7950),(&0,&0)),
    ring_0 sqrt2i_field) /\
   h10q_liota =
   (((&0,&0),(&1,&0)),ring_0 sqrt2i_field,ring_0 sqrt2i_field,
    ring_0 sqrt2i_field)`,
  REWRITE_TAC[h10q_lcurve; h10q_lccurve; h10q_liota; SQRT2I_FIELD_CLAUSES]);;

let HMD_LSETUP = prove
 (`field sqrt2i_field /\
   ring_0 sqrt2i_field IN ring_carrier sqrt2i_field /\
   ((-- &11243,&7950),(&0,&0)) IN ring_carrier sqrt2i_field /\
   ((-- &11243,-- &7950),(&0,&0)) IN ring_carrier sqrt2i_field`,
  SIMP_TAC[SQRT2I_FIELD_NUMBER_FIELD; SQRT2I_FIELD_CLAUSES;
    RATIONAL_CLOSED]);;

(* A law of the action for a general curve and automorphism, read at the     *)
(* curve h10q_lcurve and at h10q_liota.                                      *)

let HMD_L_RULE th =
  REWRITE_RULE[IN]
   (REWRITE_RULE[HMD_LSETUP; GSYM(CONJUNCT1 HMD_SHAPES); H10Q_LCURVE_GROUP]
     (ISPECL [`sqrt2i_field`; `ring_0 sqrt2i_field`; `ring_0 sqrt2i_field`;
              `ring_0 sqrt2i_field`;
              `((-- &11243,&7950),(&0,&0)):(real#real)#(real#real)`;
              `ring_0 sqrt2i_field`; `h10q_liota`] th));;

let HMD_ACTION = prove
 (`(!m n Q. ec_curve h10q_lcurve Q
            ==> ec_curve h10q_lcurve
                  (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q)) /\
   (!m n Q Q'.
       ec_curve h10q_lcurve Q /\ ec_curve h10q_lcurve Q'
       ==> ec_aut_comb h10q_lcurve h10q_liota (m,n)
             (ec_add h10q_lcurve Q Q') =
           ec_add h10q_lcurve
             (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q)
             (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q')) /\
   (!m n m' n' Q.
       ec_curve h10q_lcurve Q
       ==> ec_aut_comb h10q_lcurve h10q_liota (m + m',n + n') Q =
           ec_add h10q_lcurve
             (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q)
             (ec_aut_comb h10q_lcurve h10q_liota (m',n') Q)) /\
   (!m Q. ec_curve h10q_lcurve Q
          ==> ec_aut_comb h10q_lcurve h10q_liota (m,&0) Q =
              group_zpow (ec_group h10q_lcurve) Q m) /\
   (!Q. ec_curve h10q_lcurve Q
        ==> ec_aut_comb h10q_lcurve h10q_liota (&1,&0) Q = Q /\
            ec_aut_comb h10q_lcurve h10q_liota (&0,&1) Q =
            ec_cov_point sqrt2i_field h10q_liota Q) /\
   (!m n m' n' Q.
       ec_curve h10q_lcurve Q
       ==> ec_aut_comb h10q_lcurve h10q_liota (m,n)
             (ec_aut_comb h10q_lcurve h10q_liota (m',n') Q) =
           ec_aut_comb h10q_lcurve h10q_liota
             (m * m' - n * n',m * n' + n * m') Q) /\
   (!m n Q. ec_curve h10q_lcurve Q
            ==> ec_aut_comb h10q_lcurve h10q_liota (--m,--n) Q =
                ec_neg h10q_lcurve
                  (ec_aut_comb h10q_lcurve h10q_liota (m,n) Q)) /\
   (!m n j Q. ec_curve h10q_lcurve Q
              ==> ec_aut_comb h10q_lcurve h10q_liota (m,n)
                    (group_zpow (ec_group h10q_lcurve) Q j) =
                  ec_aut_comb h10q_lcurve h10q_liota (j * m,j * n) Q)`,
  REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC(HMD_L_RULE EC_AUT_COMB_IN_CARRIER);
    MP_TAC(HMD_L_RULE EC_AUT_COMB_HOM) THEN
    ASM_SIMP_TAC[group_homomorphism; H10Q_LCURVE_GROUP; IN];
    MATCH_ACCEPT_TAC(HMD_L_RULE EC_AUT_COMB_ADD);
    SIMP_TAC[HMD_L_RULE EC_AUT_COMB_INT];
    SIMP_TAC[HMD_L_RULE EC_AUT_COMB_ONE; HMD_L_RULE EC_AUT_COMB_COV_POINT];
    ASM_SMT_TAC[EC_AUT_COMB_MUL; HMD_LSETUP; SQRT2I_I; HMD_SHAPES;
      H10Q_LCURVE_GROUP; IN];
    MATCH_ACCEPT_TAC(HMD_L_RULE EC_AUT_COMB_NEG);
    MATCH_ACCEPT_TAC(HMD_L_RULE EC_AUT_COMB_ZPOW)]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary points.                                                     *)
(* ------------------------------------------------------------------------- *)

let HMD_P0L = prove
 (`ec_curve h10q_lcurve (h10_lift(h10_pt(&1)))`,
  SIMP_TAC[el 4 (CONJUNCTS H10_LIFT); HMD_PT_CURVE]);;

let HMD_AUX_CURVE = prove
 (`!c. ec_curve h10q_lcurve (h10_aux c)`,
  SIMP_TAC[FORALL_PAIR_THM; h10_aux; el 0 (CONJUNCTS HMD_ACTION); HMD_P0L]);;

let H10_AUX_EQ_NONE = prove
 (`!a b. h10_aux(a,b) = NONE <=> a = &0 /\ b = &0`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[H10Q_LCURVE_COMB_EQ_NONE; HMD_PT_CARRIER; HMD_PT_ZPOW_1;
      HMD_PT_EQ_NONE; h10_aux; h10_lift];
    STRIP_TAC THEN ASM_SIMP_TAC[h10_aux; el 3 (CONJUNCTS HMD_ACTION); HMD_P0L;
      GROUP_ZPOW_0; H10Q_LCURVE_GROUP]]);;

let HMD_AUX_ADD = prove
 (`!a b c d. h10_aux(a + c,b + d) =
             ec_add h10q_lcurve (h10_aux(a,b)) (h10_aux(c,d))`,
  SIMP_TAC[h10_aux; el 2 (CONJUNCTS HMD_ACTION); HMD_P0L]);;

let HMD_AUX_NEG = prove
 (`!a b. h10_aux(--a,--b) = ec_neg h10q_lcurve (h10_aux(a,b))`,
  SIMP_TAC[h10_aux; el 6 (CONJUNCTS HMD_ACTION); HMD_P0L]);;

let HMD_AUX_SUB = prove
 (`!a b c d. h10_aux(a - c,b - d) =
             ec_add h10q_lcurve (h10_aux(a,b))
                                (ec_neg h10q_lcurve (h10_aux(c,d)))`,
  REWRITE_TAC[INT_SUB; HMD_AUX_ADD; HMD_AUX_NEG]);;

let HMD_AUX_MUL = prove
 (`!a b c d. ec_aut_comb h10q_lcurve h10q_liota (a,b) (h10_aux(c,d)) =
             h10_aux(a * c - b * d,a * d + b * c)`,
  SIMP_TAC[h10_aux; el 5 (CONJUNCTS HMD_ACTION); HMD_P0L]);;

let HMD_AUX_IOTA = prove
 (`!a b. ec_cov_point sqrt2i_field h10q_liota (h10_aux(a,b)) =
         h10_aux(--b,a)`,
  ASM_SMT_TAC[HMD_ACTION; HMD_AUX_CURVE; HMD_AUX_MUL]);;

let H10_AUX_ZPOW = prove
 (`!m n j. group_zpow (ec_group h10q_lcurve) (h10_aux(m,n)) j =
           h10_aux(m * j,n * j)`,
  ASM_SMT_TAC[HMD_ACTION; HMD_AUX_CURVE; HMD_AUX_MUL]);;

let HMD_LIFT_PT = prove
 (`!n. h10_lift(h10_pt n) = h10_aux(n,&0)`,
  ASM_SMT_TAC[h10_aux; HMD_ACTION; HMD_P0L; GROUP_HOMOMORPHISM_ZPOW;
    HMD_LIFT_HOM; HMD_PT_CARRIER; HMD_PT_ZPOW_1]);;

let H10_AUX_PT = prove
 (`(!n. h10_lift(h10_pt n) = h10_aux(n,&0)) /\
   (!n. ec_cov_point sqrt2i_field h10q_liota (h10_lift(h10_pt n)) =
        h10_aux(&0,n)) /\
   (!a b. h10_aux(a,b) =
          ec_add h10q_lcurve
            (h10_lift(h10_pt a))
            (ec_cov_point sqrt2i_field h10q_liota (h10_lift(h10_pt b)))) /\
   (!a b n. ec_aut_comb h10q_lcurve h10q_liota (a,b) (h10_lift(h10_pt n)) =
            h10_aux(a * n,b * n)) /\
   (!n. ?Q. ec_curve h10q_curve Q /\
            h10_lift(h10_pt n) =
            ec_aut_comb h10q_lcurve h10q_liota (&2,&0) (h10_lift Q))`,
  REWRITE_TAC[HMD_LIFT_PT; HMD_AUX_IOTA; INT_NEG_0; GSYM HMD_AUX_ADD;
              INT_ADD_RID; HMD_AUX_MUL; INT_MUL_RZERO;
              INT_SUB_RZERO; INT_ADD_LID] THEN
  X_GEN_TAC `n:int` THEN
  ASM_SMT_TAC[H10_PT_DOUBLE; HMD_LIFT_PT; H10_LIFT; HMD_ACTION]);;

(* ------------------------------------------------------------------------- *)
(* The points sigma(P - U) of the conjugate curve.                           *)
(* ------------------------------------------------------------------------- *)

let HMD_CPT_SIGMA = prove
 (`!n a b. h10_cpt (h10_pt n) (h10_aux(a,b)) =
           ec_map sqrt2i_sigma (h10_aux(n - a,--b))`,
  REWRITE_TAC[h10_cpt; HMD_LIFT_PT; GSYM HMD_AUX_SUB; INT_SUB_LZERO]);;

let HMD_SIGMA_AUX = prove
 (`!a b. ec_map sqrt2i_sigma (h10_aux(a,b)) =
         ec_aut_comb h10q_lccurve h10q_liota (a,b)
           (ec_map sqrt2i_sigma (h10_lift(h10_pt(&1))))`,
  SIMP_TAC[h10_aux; H10Q_LCURVE_SIGMA; HMD_P0L]);;

let H10_CPT_AUX = prove
 (`(!a b. ec_map sqrt2i_sigma (h10_aux(a,b)) =
          ec_aut_comb h10q_lccurve h10q_liota (a,b)
            (ec_map sqrt2i_sigma (h10_lift(h10_pt(&1))))) /\
   (!n a b. h10_cpt (h10_pt n) (h10_aux(a,b)) =
            ec_map sqrt2i_sigma (h10_aux(n - a,--b))) /\
   (!n a b. h10_cpt (h10_pt n) (h10_aux(a,b)) =
            ec_aut_comb h10q_lccurve h10q_liota (n - a,--b)
              (ec_map sqrt2i_sigma (h10_lift(h10_pt(&1))))) /\
   (!n a b. h10_cpt (h10_pt n) (h10_aux(a,b)) = NONE <=>
            a = n /\ b = &0)`,
  REWRITE_TAC[HMD_CPT_SIGMA; SWG_EC_MAP_EQ_NONE; H10_AUX_EQ_NONE;
    GSYM HMD_SIGMA_AUX] THEN INT_ARITH_TAC);;

let H10_AUX_CURVE = prove
 (`(!c. ec_curve h10q_lcurve (h10_aux c)) /\
   (!n. ec_curve h10q_lcurve (h10_lift(h10_pt n))) /\
   (!c. ec_curve h10q_lccurve (ec_map sqrt2i_sigma (h10_aux c))) /\
   (!n c. ec_curve h10q_lccurve (h10_cpt (h10_pt n) (h10_aux c)))`,
  SIMP_TAC[HMD_AUX_CURVE; HMD_LIFT_PT; FORALL_PAIR_THM; HMD_CPT_SIGMA;
    HMD_SIGMA]);;

let H10_CPT_ZPOW = prove
 (`!m n j. group_zpow (ec_group h10q_lccurve)
             (h10_cpt (h10_pt(&1)) (h10_aux(m,n))) j =
           h10_cpt (h10_pt j) (h10_aux(m * j,n * j))`,
  ASM_SMT_TAC[HMD_CPT_SIGMA; HMD_SIGMA; HMD_AUX_CURVE; H10_AUX_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* No zero coordinates: the auxiliary points have no point of order 2.       *)
(* ------------------------------------------------------------------------- *)

let HMD_AUX_NONZERO = prove
 (`!c x y. h10_aux c = SOME(x,y)
           ==> ~(x = ring_0 sqrt2i_field) /\ ~(y = ring_0 sqrt2i_field)`,
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[HMD_AUX_ADD; HMD_AUX_CURVE; EC_X3_AX_ZERO_COORD;
    HMD_LSETUP; HMD_SHAPES; H10_AUX_EQ_NONE]);;

let HMD_SIGMA_EQ_0 = prove
 (`!z. sqrt2i_sigma z = ring_0 sqrt2i_field <=> z = ring_0 sqrt2i_field`,
  REWRITE_TAC[FORALL_PAIR_THM; SQRT2I_SIGMA; SQRT2I_FIELD_CLAUSES; PAIR_EQ;
              REAL_NEG_EQ_0]);;

let H10_AUX_NONZERO = prove
 (`(!c x y. h10_aux c = SOME(x,y)
            ==> ~(x = ring_0 sqrt2i_field) /\ ~(y = ring_0 sqrt2i_field)) /\
   (!n c x y. h10_cpt (h10_pt n) (h10_aux c) = SOME(x,y)
              ==> ~(x = ring_0 sqrt2i_field) /\
                  ~(y = ring_0 sqrt2i_field))`,
  REWRITE_TAC[HMD_AUX_NONZERO] THEN
  GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  REWRITE_TAC[HMD_CPT_SIGMA] THEN
  MP_TAC(SPEC `(n - a:int,--b:int)` HMD_AUX_NONZERO) THEN
  SPEC_TAC(`h10_aux(n - a,--b)`,
    `U:(((real#real)#(real#real))#((real#real)#(real#real)))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; ec_map] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[ec_map; HMD_SIGMA_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The test values of a triple of auxiliary points are elements of L.        *)
(* ------------------------------------------------------------------------- *)

let HMD_VALUES_CARRIER = prove
 (`(!U. ec_curve h10q_lcurve U
        ==> h10_rho U IN ring_carrier sqrt2i_field /\
            nf_ec_tcoord sqrt2i_field U IN ring_carrier sqrt2i_field) /\
   (!U. ec_curve h10q_lccurve U
        ==> h10_rho U IN ring_carrier sqrt2i_field /\
            nf_ec_tcoord sqrt2i_field U IN ring_carrier sqrt2i_field)`,
  REWRITE_TAC[HMD_SHAPES] THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  (CONJ_TAC THENL
    [POP_ASSUM MP_TAC THEN
     SPEC_TAC(`U:(((real#real)#(real#real))#((real#real)#(real#real)))option`,
       `U:(((real#real)#(real#real))#((real#real)#(real#real)))option`) THEN
     ASM_SIMP_TAC[FORALL_OPTION_THM; h10_rho; RING_0; FORALL_PAIR_THM;
       ec_curve; RING_INV];
     FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NFF_TCOORD_CARRIER)]));;

let HMD_AUX_VALUES = prove
 (`(!c. h10_rho (h10_aux c) IN ring_carrier sqrt2i_field) /\
   (!c. nf_ec_tcoord sqrt2i_field (h10_aux c) IN
        ring_carrier sqrt2i_field) /\
   (!n c. h10_rho (h10_cpt (h10_pt n) (h10_aux c)) IN
          ring_carrier sqrt2i_field) /\
   (!n c. nf_ec_tcoord sqrt2i_field (h10_cpt (h10_pt n) (h10_aux c)) IN
          ring_carrier sqrt2i_field)`,
  SIMP_TAC[HMD_VALUES_CARRIER; H10_AUX_CURVE]);;

let H10_TVALS_CARRIER = prove
 (`!n1 n2 u. h10_triple u
             ==> ALL (\X. X IN ring_carrier sqrt2i_field)
                     (h10_tvals (h10_pt n1,h10_pt n2) u)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; h10_triple; h10_tvals; ALL; h10_tq] THEN
  ASM_SMT_TAC[RING_SUB; RING_POW; RING_DIV; HMD_AUX_VALUES]);;

(* ------------------------------------------------------------------------- *)
(* The test value 1/x and the kernel of reduction.                           *)
(* ------------------------------------------------------------------------- *)

let HMD_COEFF = prove
 (`!P. prime_ideal (ring_of_integers sqrt2i_field) P /\
       ~(P = {ring_0 sqrt2i_field})
       ==> nf_pint sqrt2i_field P (ring_0 sqrt2i_field) /\
           nf_pint sqrt2i_field P ((-- &11243,&7950),(&0,&0)) /\
           nf_pint sqrt2i_field P ((-- &11243,-- &7950),(&0,&0))`,
  ASM_SMT_TAC[nf_pint; RING_0; NF_PINT_INTEGER; SQRT2I_FIELD_NUMBER_FIELD;
    SQRT2I_EMBED; SWG_CARRIER; SWG_INTEGERS]);;

let HMD_RHO_FILT = prove
 (`!P a U.
        prime_ideal (ring_of_integers sqrt2i_field) P /\
        ~(P = {ring_0 sqrt2i_field}) /\
        nf_pint sqrt2i_field P a /\
        ec_curve (sqrt2i_field,ring_0 sqrt2i_field,ring_0 sqrt2i_field,
                  ring_0 sqrt2i_field,a,ring_0 sqrt2i_field) U /\
        (!x y. U = SOME(x,y) ==> ~(x = ring_0 sqrt2i_field))
        ==> (nf_pmult sqrt2i_field P 1 (h10_rho U) <=>
             nf_ec_filt sqrt2i_field P 1 U)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[h10_rho; nf_ec_filt; NF_PMULT_ZERO]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[h10_rho; NF_EC_FILT_POINT_INV; nf_pint;
    RING_0; SQRT2I_FIELD_NUMBER_FIELD]);;

let H10_RHO_FILT = prove
 (`(!P c. prime_ideal (ring_of_integers sqrt2i_field) P /\
          ~(P = {ring_0 sqrt2i_field})
          ==> (nf_pmult sqrt2i_field P 1 (h10_rho (h10_aux c)) <=>
               nf_ec_filt sqrt2i_field P 1 (h10_aux c))) /\
   (!P n c. prime_ideal (ring_of_integers sqrt2i_field) P /\
            ~(P = {ring_0 sqrt2i_field})
            ==> (nf_pmult sqrt2i_field P 1
                   (h10_rho (h10_cpt (h10_pt n) (h10_aux c))) <=>
                 nf_ec_filt sqrt2i_field P 1
                   (h10_cpt (h10_pt n) (h10_aux c))))`,
  ASM_SMT_TAC[HMD_RHO_FILT; HMD_COEFF; HMD_SHAPES; H10_AUX_CURVE;
    H10_AUX_NONZERO]);;
