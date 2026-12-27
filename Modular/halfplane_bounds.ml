(* ========================================================================= *)
(* Two bounds on the upper half-plane.                                       *)
(*                                                                           *)
(* BOUNDED_PERIODIC_HALFPLANE: a continuous function on the upper half-plane *)
(* with a real period p > 0 that is bounded near the cusp at infinity, that  *)
(* is, on some half-plane y <= Im z, is bounded on every half-plane          *)
(* b <= Im z with b > 0. Indeed every point z with b <= Im z < y is a        *)
(* translate by a multiple of p of a point of the compact rectangle          *)
(* 0 <= Re z <= p, b <= Im z <= y, which lies in the upper half-plane. The   *)
(* hypothesis holds in particular when the function has a limit at the cusp  *)
(* (BOUNDED_PERIODIC_HALFPLANE_LIM). These are the usual statements that a   *)
(* function on the upper half-plane which is invariant under z |-> z + p and *)
(* bounded (or continuous) at the cusp is bounded away from the real axis.   *)
(*                                                                           *)
(* IM_FRACTIONAL_LINEAR_MODULAR_LE_MAX: for g in the modular group and z in  *)
(* the upper half-plane, Im(g z) <= max (Im z) (1 / Im z). For the matrix g  *)
(* with the rows (a,b), (c,d), Im(g z) = Im z / |c z + d|^2; when c = 0 the  *)
(* map is a translation, and when c is not 0 then |c z + d| >= |c| Im z      *)
(* >= Im z (J.-P. Serre, A Course in Arithmetic, VII.1.2).                   *)
(* ========================================================================= *)

needs "Modular/modular_action.ml";;
needs "Multivariate/periodic_holomorphic.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Periodic functions that are bounded near the cusp.                        *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_PERIODIC_HALFPLANE = prove
 (`!(f:complex->real^N) p b.
        &0 < p /\ &0 < b /\ f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?C. &0 < C /\ !z. b <= Im z ==> norm(f z) <= C`,
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `y:real`)) THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`; `interval[complex(&0,b),complex(p,max b y)]`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; IN_UPPER_HALFPLANE; IN_INTERVAL;
      DIMINDEX_2; IM_DEF; IM];
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED)] THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_INTERVAL; DIMINDEX_2; FORALL_2;
              GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  EXISTS_TAC `abs B + abs K + &1` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y <= Im z` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= B ==> x <= abs B + abs K + &1`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->real^N`; `p:real`; `&0`]
    PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(MP_TAC o SPECL [`--floor(Re z / p)`; `z:complex`]) THEN
  ASM_SMT_TAC[INTEGER_CLOSED; FLOOR; IN_UPPER_HALFPLANE; RE_ADD; IM_ADD; RE_CX;
    IM_CX; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ]);;

let BOUNDED_PERIODIC_HALFPLANE_LIM = prove
 (`!(f:complex->real^N) p b l.
        &0 < p /\ &0 < b /\ f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (f --> l) at_im_posinfinity
        ==> ?C. &0 < C /\ !z. b <= Im z ==> norm(f z) <= C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BOUNDED_PERIODIC_HALFPLANE THEN
  EXISTS_TAC `p:real` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `norm(l:real^N) + &1` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&1` o GEN_REWRITE_RULE I [tendsto]) THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[] THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The height of the points of an orbit of the modular group.                *)
(* ------------------------------------------------------------------------- *)

let IM_FRACTIONAL_LINEAR_MODULAR_LE_MAX = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> Im(fractional_linear g z) <= max (Im z) (inv(Im z))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(g:int^2^2)$2$1 = &0` THENL
   [MP_TAC(SPEC_ALL MODULAR_GROUP_UPPER_TRIANGULAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; int_neg_th; CX_NEG;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_DIV_1;
                COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN
    ASM_SMT_TAC[complex_div; COMPLEX_INV_NEG; COMPLEX_INV_1; COMPLEX_MUL_RNEG;
      COMPLEX_MUL_RID; IM_ADD; IM_NEG;
      IM_CX];
    ASM_SMT_TAC[IM_FRACTIONAL_LINEAR_MODULAR_LE_INV]]);;
