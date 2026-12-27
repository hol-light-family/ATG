(* ========================================================================= *)
(* The modular parametrizations of the curves                                *)
(*                                                                           *)
(*      A : y^2 = x^3 + 4 x          and          E : y^2 = x^3 - x          *)
(*                                                                           *)
(* by the modular curves X_0(32) and X_0(64), as maps on the upper half      *)
(* plane, in the theta coordinates s = fermat_s z, t = fermat_t z of         *)
(* Modular/fermat_theta.ml, which satisfy s^4 + t^4 = 1.                     *)
(*                                                                           *)
(* x032_point z is the point (2 s^2/(1 - t^2), 4 s/(1 - t^2)) of A (the      *)
(* curve curve_a32 over the complex numbers), x064_psi z a point of E        *)
(* (tyz_curve complex_ring); they are the maps fermat_alpha32 and            *)
(* fermat_psi of Elliptic/fermat_quartic.ml at the point (s,t) of the        *)
(* Fermat quartic over the complex numbers (X032_POINT_FERMAT,               *)
(* X064_PSI_FERMAT, FERMAT_POINT_THETA). The results:                        *)
(*                                                                           *)
(* - the curve A: its group, the 2-isogeny phihat : E -> A with kernel       *)
(*   {O, (0,0)}, the point (2,4) of order 4, complex conjugation             *)
(*   (CURVE_A32_GROUP, CURVE_A32_ISOGENY, CURVE_A32_TORSION, CURVE_A32_CNJ); *)
(* - the points lie on the curves (X064_PSI_CURVE);                          *)
(* - x032_point(2 z) is fermat_beta32 at (s,t) (X032_POINT_DOUBLE), and      *)
(*                                                                           *)
(*      phihat(x064_psi z) = x032_point z + x032_point(2 z)                  *)
(*                                                                           *)
(*   (X064_PSI_ISOGENY);                                                     *)
(* - the Fricke involutions z |-> -1/(32 z) and z |-> -1/(64 z):             *)
(*                                                                           *)
(*      x032_point(-1/(32 z)) = -x032_point z + (2,4),                       *)
(*      x064_psi z = -x064_psi(-1/(64 z)) + (1,0)                            *)
(*                                                                           *)
(*   (X032_POINT_FRICKE, X064_PSI_FRICKE_SYM);                               *)
(* - complex conjugation: the value at -cnj z is the conjugate point         *)
(*   (X064_PSI_CNJ, X032_POINT_CNJ);                                         *)
(* - x064_psi is invariant under Gamma_0(64), x032_point under Gamma_0(32)   *)
(*   (X064_PSI_INVARIANT, X032_POINT_INVARIANT).                             *)
(*                                                                           *)
(* The isogeny relation and the relations with the Fricke involutions are    *)
(* the properties of the two parametrizations on which the theory of the     *)
(* Heegner points of level 32 and 64 on these curves rests (B. Gross,        *)
(* "Heegner points on X_0(N)", in: Modular forms, Ellis Horwood 1984;        *)
(* Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus points and           *)
(* congruent number problem", Asian J. Math. 21 (2017)). Here they are       *)
(* identities between rational functions on the quartic s^4 + t^4 = 1,       *)
(* proved over any field in Elliptic/fermat_quartic.ml, fermat_isogeny.ml    *)
(* and fermat_fricke.ml, together with the behaviour of s and t under        *)
(* z |-> 2 z, z |-> -1/(64 z), z |-> -cnj z and under                        *)
(* Gamma_0(64) and Gamma_0(32), which are theta identities of Jacobi         *)
(* (Modular/fermat_theta.ml, Modular/fermat_level.ml).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 26 theorems of this file are kept.  *)

needs "Modular/fermat_theta.ml";;
needs "Modular/fermat_level.ml";;
needs "Elliptic/fermat_quartic.ml";;
needs "Elliptic/fermat_isogeny.ml";;
needs "Elliptic/fermat_fricke.ml";;
needs "Congruent/inputs.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The curve A over the complex numbers and the two maps.                    *)
(* ------------------------------------------------------------------------- *)

let curve_a32 = new_definition
 `curve_a32 = (complex_ring,Cx(&0),Cx(&0),Cx(&0),Cx(&4),Cx(&0))`;;

let x032_point = new_definition
 `x032_point z =
    SOME(Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2),
         Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2))`;;

let x064_psi = new_definition
 `x064_psi z =
    SOME((fermat_s z pow 3 - fermat_s z pow 2 -
          (fermat_t z pow 2 - Cx(&1)) * fermat_s z + fermat_t z pow 3 -
          Cx(&1)) /
         (fermat_t z pow 2 * (fermat_t z - Cx(&1))),
         --(((fermat_t z + Cx(&2)) * (fermat_s z pow 3 - fermat_s z pow 2) -
             (fermat_t z pow 3 - fermat_t z - Cx(&2)) * fermat_s z +
             (Cx(&2) * fermat_t z pow 3 + Cx(&3) * fermat_t z pow 2 +
              Cx(&3) * fermat_t z + Cx(&2)) * (fermat_t z - Cx(&1))) /
            (fermat_t z pow 3 * (fermat_t z - Cx(&1)))))`;;

(* ------------------------------------------------------------------------- *)
(* The two maps are the maps fermat_alpha32 and fermat_psi of the Fermat     *)
(* quartic over the complex numbers at the point (fermat_s z,fermat_t z),    *)
(* which lies on the quartic for z in the upper half plane.                  *)
(* ------------------------------------------------------------------------- *)

let X032_POINT_FERMAT = prove
 (`!z. x032_point z = fermat_alpha32 complex_ring (fermat_s z,fermat_t z)`,
  ASM_SMT_TAC[x032_point; fermat_alpha32; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_NUM; COMPLEX_RING_SUB; COMPLEX_RING_DIV; COMPLEX_RING_POW;
    complex_div; COMPLEX_MUL_ASSOC]);;

let X064_PSI_FERMAT = prove
 (`!z. x064_psi z = fermat_psi complex_ring (fermat_s z,fermat_t z)`,
  GEN_TAC THEN
  REWRITE_TAC[x064_psi; fermat_psi; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
    COMPLEX_RING_SUB; COMPLEX_RING_DIV; COMPLEX_RING_POW; option_INJ;
    PAIR_EQ] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let FERMAT_POINT_COMPLEX = prove
 (`!s t. fermat_point complex_ring (s,t) <=>
         s pow 4 + t pow 4 = Cx(&1) /\ ~(s = Cx(&0)) /\ ~(t = Cx(&0))`,
  REWRITE_TAC[fermat_point; COMPLEX_RING_CLAUSES; COMPLEX_RING_POW;
              IN_UNIV]);;

let FERMAT_POINT_THETA = prove
 (`!z. z IN upper_halfplane
       ==> fermat_point complex_ring (fermat_s z,fermat_t z)`,
  REWRITE_TAC[FERMAT_POINT_COMPLEX; FERMAT_THETA_QUARTIC]);;

(* ------------------------------------------------------------------------- *)
(* The curves E and A over the complex numbers: both are nonsingular, and    *)
(* phihat = ec_isog2 complex_ring (0,-1), (x,y) |-> (y^2/x^2,                *)
(* y (x^2 + 1)/x^2), is a homomorphism E -> A with kernel {O, (0,0)}. The    *)
(* point (2,4) of A and the point (1,0) of E.                                *)
(* ------------------------------------------------------------------------- *)

let MODPARAM_ISOG2 = prove
 (`ec_nonsingular(tyz_curve complex_ring) /\
   ec_nonsingular curve_a32 /\
   group_homomorphism
    (ec_group(tyz_curve complex_ring),ec_group curve_a32)
    (ec_isog2 complex_ring (Cx(&0),--Cx(&1))) /\
   (!p. ec_curve (tyz_curve complex_ring) p
        ==> ec_curve curve_a32 (ec_isog2 complex_ring (Cx(&0),--Cx(&1)) p) /\
            (ec_isog2 complex_ring (Cx(&0),--Cx(&1)) p = NONE <=>
             p = NONE \/ p = SOME(Cx(&0),Cx(&0))))`,
  ASM_SMT_TAC[EC_X3_MINUS_X_ISOG2; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_NUM; tyz_curve; curve_a32; CX_INJ]);;

let MODPARAM_TORSION = prove
 (`ec_curve curve_a32 (SOME(Cx(&2),Cx(&4))) /\
   ec_add curve_a32 (SOME(Cx(&2),Cx(&4))) (SOME(Cx(&2),Cx(&4))) =
   SOME(Cx(&0),Cx(&0)) /\
   ec_add curve_a32 (SOME(Cx(&0),Cx(&0))) (SOME(Cx(&0),Cx(&0))) = NONE /\
   ec_isog2 complex_ring (Cx(&0),--Cx(&1)) (SOME(Cx(&1),Cx(&0))) =
   SOME(Cx(&0),Cx(&0))`,
  ASM_SMT_TAC[EC_X3_PLUS_4X_TORSION; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_NUM; curve_a32; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The group of the complex points of A.                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_A32_GROUP = prove
 (`abelian_group(ec_group curve_a32) /\
   group_carrier(ec_group curve_a32) = ec_curve curve_a32`,
  ASM_SMT_TAC[MODPARAM_ISOG2; curve_a32; ABELIAN_EC_GROUP;
    EC_GROUP_NONSINGULAR; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES]);;

let MODPARAM_A32_OPERATIONS = prove
 (`group_id(ec_group curve_a32) = NONE /\
   group_inv(ec_group curve_a32) = ec_neg curve_a32 /\
   group_mul(ec_group curve_a32) = ec_add curve_a32`,
  SIMP_TAC[curve_a32; EC_GROUP; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
    IN_UNIV]);;

let MODPARAM_TYZ_CARRIER = prove
 (`group_carrier(ec_group(tyz_curve complex_ring)) =
   ec_curve(tyz_curve complex_ring)`,
  ASM_SMT_TAC[MODPARAM_ISOG2; tyz_curve; EC_GROUP_NONSINGULAR;
    FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The 2-isogeny phihat : E -> A and its kernel.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_A32_ISOGENY = prove
 (`group_homomorphism
     (ec_group(tyz_curve complex_ring),ec_group curve_a32)
     (ec_isog2 complex_ring (Cx(&0),--Cx(&1))) /\
   (!p. p IN group_carrier(ec_group(tyz_curve complex_ring))
        ==> (ec_isog2 complex_ring (Cx(&0),--Cx(&1)) p = NONE <=>
             p = NONE \/ p = SOME(Cx(&0),Cx(&0))))`,
  ASM_SMT_TAC[MODPARAM_ISOG2; MODPARAM_TYZ_CARRIER; IN]);;

(* ------------------------------------------------------------------------- *)
(* The point T = (2,4) of A has order 4: 2 T = (0,0) and 2 (0,0) = O. The    *)
(* point (1,0) of E is mapped to 2 T by phihat.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_A32_TORSION = prove
 (`SOME(Cx(&2),Cx(&4)) IN group_carrier(ec_group curve_a32) /\
   group_element_order (ec_group curve_a32) (SOME(Cx(&2),Cx(&4))) = 4 /\
   ec_add curve_a32 (SOME(Cx(&2),Cx(&4))) (SOME(Cx(&2),Cx(&4))) =
   SOME(Cx(&0),Cx(&0)) /\
   ec_isog2 complex_ring (Cx(&0),--Cx(&1)) (SOME(Cx(&1),Cx(&0))) =
   SOME(Cx(&0),Cx(&0))`,
  REWRITE_TAC[MODPARAM_TORSION] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[CURVE_A32_GROUP; IN; MODPARAM_TORSION];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group curve_a32`; `SOME(Cx(&2),Cx(&4))`; `2`; `1`]
   GROUP_ELEMENT_ORDER_UNIQUE_PRIMEPOW) THEN
  ASM_SMT_TAC[PRIME_2; GROUP_POW_MUL; GROUP_POW_2; GROUP_MUL;
    MODPARAM_A32_OPERATIONS; MODPARAM_TORSION]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation of the coordinates is a homomorphism of the group of  *)
(* A to itself.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_A32_CNJ = prove
 (`group_homomorphism (ec_group curve_a32,ec_group curve_a32) (ec_map cnj)`,
  ASM_SMT_TAC[EC_MAP_GROUP_HOMOMORPHISM; CNJ_CX; ec_nonsingular; curve_a32;
    FIELD_COMPLEX_RING; ring_monomorphism; RING_HOMOMORPHISM_CNJ; CNJ_INJ;
    COMPLEX_RING_CLAUSES; MODPARAM_ISOG2]);;

(* ------------------------------------------------------------------------- *)
(* On the upper half plane the two maps take values on the curves.           *)
(* ------------------------------------------------------------------------- *)

let X064_PSI_CURVE = prove
 (`!z. z IN upper_halfplane
       ==> ec_curve curve_a32 (x032_point z) /\
           ec_curve (tyz_curve complex_ring) (x064_psi z)`,
  ASM_SMT_TAC[FERMAT_POINT_THETA; FERMAT_ALPHA32_CURVE; FERMAT_PSI_CURVE;
    FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; tyz_curve;
    curve_a32; X032_POINT_FERMAT; X064_PSI_FERMAT]);;

(* ------------------------------------------------------------------------- *)
(* Duplication: x032_point(2 z) is the point fermat_beta32 at (s,t). With    *)
(* s(2 z) = (1 - t^2)/s^2 and t(2 z)^2 = 2 t/(1 + t^2) its coordinates are   *)
(* 2 (1 - t^2)^2 (1 + t^2)/(s^4 (1 - t)^2) = 2 (1 + t)/(1 - t) and           *)
(* 4 (1 - t^2) (1 + t^2)/(s^2 (1 - t)^2) = 4 s^2/(1 - t)^2, as               *)
(* s^4 = (1 - t) (1 + t) (1 + t^2).                                          *)
(* ------------------------------------------------------------------------- *)

let X032_POINT_DOUBLE = prove
 (`!z. z IN upper_halfplane
       ==> x032_point(Cx(&2) * z) =
           fermat_beta32 complex_ring (fermat_s z,fermat_t z)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `fermat_s z`; `fermat_t z`]
    FERMAT_POINT_UNITS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  ASM_SIMP_TAC[FERMAT_POINT_THETA; FIELD_COMPLEX_RING; x032_point;
    FERMAT_THETA_DUPLICATION; fermat_beta32; COMPLEX_RING_CLAUSES;
    COMPLEX_RING_OF_NUM; COMPLEX_RING_SUB; COMPLEX_RING_DIV; COMPLEX_RING_POW;
    option_INJ; PAIR_EQ] THEN
  SPEC_TAC(`fermat_t z`,`t:complex`) THEN
  SPEC_TAC(`fermat_s z`,`s:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The isogeny relation: phihat(x064_psi z) = x032_point z + x032_point(2 z) *)
(* in the group of A.                                                        *)
(* ------------------------------------------------------------------------- *)

let X064_PSI_ISOGENY = prove
 (`!z. z IN upper_halfplane
       ==> ec_isog2 complex_ring (Cx(&0),--Cx(&1)) (x064_psi z) =
           ec_add curve_a32 (x032_point z) (x032_point(Cx(&2) * z))`,
  ASM_SMT_TAC[X032_POINT_DOUBLE; X032_POINT_FERMAT; X064_PSI_FERMAT;
    FERMAT_PSI_ISOGENY; FERMAT_POINT_THETA; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; curve_a32; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involutions. z |-> -1/(64 z) exchanges s and t. At level 32,   *)
(* with w = z/2: the point at -1/(32 z) = -1/(64 w) is fermat_alpha32 at     *)
(* (t(w),s(w)), and the point at z = 2 w is fermat_beta32 at (s(w),t(w)).    *)
(* ------------------------------------------------------------------------- *)

let X032_POINT_FRICKE = prove
 (`!z. z IN upper_halfplane
       ==> x032_point(--inv(Cx(&32) * z)) =
           ec_add curve_a32 (ec_neg curve_a32 (x032_point z))
                            (SOME(Cx(&2),Cx(&4)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `z / Cx(&2) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fermat_s(z / Cx(&2))`; `fermat_t(z / Cx(&2))`]
   FERMAT_ALPHA32_SWAP) THEN
  MP_TAC(SPEC `z / Cx(&2)` X032_POINT_DOUBLE) THEN
  MP_TAC(SPEC `z / Cx(&2)` FERMAT_THETA_FRICKE) THEN
  ASM_SIMP_TAC[FERMAT_POINT_THETA; FIELD_COMPLEX_RING] THEN
  SUBGOAL_THEN
   `Cx(&64) * z / Cx(&2) = Cx(&32) * z /\ Cx(&2) * z / Cx(&2) = z`
   (fun th -> REWRITE_TAC[th])
  THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[X032_POINT_FERMAT; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM;
    curve_a32; CX_INJ]);;

let X064_PSI_FRICKE_SYM = prove
 (`!z. z IN upper_halfplane
       ==> x064_psi z =
           ec_add (tyz_curve complex_ring)
                  (ec_neg (tyz_curve complex_ring)
                          (x064_psi(--inv(Cx(&64) * z))))
                  (SOME(Cx(&1),Cx(&0)))`,
  ASM_SMT_TAC[X064_PSI_FERMAT; FERMAT_THETA_FRICKE; FERMAT_PSI_SWAP;
    FERMAT_POINT_SWAP; FERMAT_POINT_THETA; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM; tyz_curve; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation: s and t at -cnj z are the conjugates of s and t at   *)
(* z, and the two maps have rational coefficients.                           *)
(* ------------------------------------------------------------------------- *)

let X064_PSI_CNJ = prove
 (`!z. z IN upper_halfplane
       ==> x064_psi(--cnj z) = ec_map cnj (x064_psi z)`,
  ASM_SMT_TAC[X064_PSI_FERMAT; FERMAT_THETA_CNJ; FERMAT_PSI_MAP;
    FIELD_COMPLEX_RING; RING_HOMOMORPHISM_CNJ; COMPLEX_RING_CLAUSES]);;

let X032_POINT_CNJ = prove
 (`!z. z IN upper_halfplane
       ==> x032_point(--cnj z) = ec_map cnj (x032_point z)`,
  ASM_SMT_TAC[X032_POINT_FERMAT; FERMAT_THETA_CNJ; FERMAT_ALPHA32_MAP;
    FIELD_COMPLEX_RING; RING_HOMOMORPHISM_CNJ; COMPLEX_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Invariance: x064_psi under Gamma_0(64); x032_point, in which t occurs     *)
(* only as t^2, under Gamma_0(32).                                           *)
(* ------------------------------------------------------------------------- *)

let X064_PSI_INVARIANT = prove
 (`!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
         ==> x064_psi(fractional_linear g z) = x064_psi z`,
  ASM_SMT_TAC[x064_psi; FERMAT_THETA_INVARIANT]);;

let X032_POINT_INVARIANT = prove
 (`!g z. g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
         ==> x032_point(fractional_linear g z) = x032_point z`,
  ASM_SMT_TAC[x032_point; FERMAT_THETA_INVARIANT_32]);;
