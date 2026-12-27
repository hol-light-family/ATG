(* ========================================================================= *)
(* Invariance of the radial measure Lambda under orthogonal maps             *)
(* (RH_INTEGRAL_COMP_RADIAL), and the rescaling identity                     *)
(* (RH_INTEGRAL_RESCALE_RADIAL): the integral of r f(x / r) against Lambda   *)
(* is the integral of f, for r > 0.                                          *)
(*                                                                           *)
(* Encoding (RH/rh_angular_defs.ml). The radial measure is the integration   *)
(* data rh_radial_integrable, rh_radial_integral (0 when not integrable),    *)
(* with the density inv(2 norm(x) pow 3). An orthogonal map of the plane is  *)
(* g:real^2->real^2 with orthogonal_transformation g; x / r is inv r % x.    *)
(* The equalities of integrals hold without a hypothesis of integrability    *)
(* (both sides are 0 when not integrable); the equivalences of integrability *)
(* are stated with them.                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_polar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RADIAL_LINEAR_CHANGE = prove
 (`!(Ff:real^2->real) Gg (g:real^2->real^2).
        linear g /\ IMAGE g (:real^2) = (:real^2) /\
        (!y. inv(&2 * norm y pow 3) * Ff y =
             abs(det(matrix g)) * (inv(&2 * norm(g y) pow 3) * Gg (g y)))
        ==> (rh_radial_integrable Ff <=> rh_radial_integrable Gg) /\
            rh_radial_integral Ff = rh_radial_integral Gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^2. lift(inv(&2 * norm x pow 3) * Gg x)`;
                 `g:real^2->real^2`; `(:real^2)`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:real^2. abs(det(matrix(g:real^2->real^2))) %
                lift(inv(&2 * norm(g x) pow 3) * Gg(g x))) =
    (\x. lift(inv(&2 * norm x pow 3) * Ff x))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM LIFT_CMUL]; ALL_TAC] THEN
  ASM_SMT_TAC[rh_radial_integrable; rh_radial_integral]);;

let RH_INTEGRAL_COMP_RADIAL = prove
 (`!(f:real^2->real) (g:real^2->real^2).
        orthogonal_transformation g
        ==> (rh_radial_integrable (\x. f(g x)) <=> rh_radial_integrable f) /\
            rh_radial_integral (\x. f(g x)) = rh_radial_integral f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RADIAL_LINEAR_CHANGE THEN EXISTS_TAC `g:real^2->real^2` THEN
  ASM_SIMP_TAC[ORTHOGONAL_TRANSFORMATION_LINEAR] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; ORTHOGONAL_TRANSFORMATION_SURJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(det(matrix(g:real^2->real^2))) = &1` SUBST1_TAC THENL
   [ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION_MATRIX; DET_ORTHOGONAL_MATRIX];
    ALL_TAC] THEN
  ASM_SMT_TAC[ORTHOGONAL_TRANSFORMATION]);;

let RH_RESCALE_RADIAL_IDENTITY = prove
 (`!r u w. &0 < r
           ==> (inv(&2) * u) * r * w =
               inv(r pow 2) * (inv(&2) * r pow 3 * u) * w`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD);;

let RH_INTEGRAL_RESCALE_RADIAL = prove
 (`!(f:real^2->real) r.
        &0 < r
        ==> (rh_radial_integrable (\x. r * f(inv r % x)) <=>
             rh_radial_integrable f) /\
            rh_radial_integral (\x. r * f(inv r % x)) = rh_radial_integral f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RADIAL_LINEAR_CHANGE THEN
  EXISTS_TAC `\x:real^2. inv r % x` THEN
  REWRITE_TAC[LINEAR_SCALING] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `r % y:real^2` THEN ASM_SIMP_TAC[VECTOR_MUL_ASSOC;
      REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(det(matrix(\x:real^2. inv r % x))) = inv(r pow 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MATRIX_CMUL; LINEAR_ID; MATRIX_ID; DET_CMUL; DET_I;
      DIMINDEX_2; REAL_MUL_RID; REAL_ABS_POW; REAL_POW_INV; REAL_ABS_INV;
      REAL_ARITH `&0 < r ==> abs r = r`];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN
  ASM_SIMP_TAC[NORM_MUL; REAL_ABS_INV; REAL_ARITH `&0 < r ==> abs r = r`;
    REAL_POW_MUL; REAL_INV_MUL; REAL_POW_INV; REAL_INV_INV;
    RH_RESCALE_RADIAL_IDENTITY]);;
