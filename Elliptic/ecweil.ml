(* ========================================================================= *)
(* Basic facts on elliptic curves and their function fields: the constants   *)
(* as a subfield of the function field (ECFTRANS_KAPPA, EC_FKAPPA), a point  *)
(* above every x over an algebraically closed field (EC_CURVE_ABOVE), the    *)
(* components of the group of a nonsingular curve and the multiples of a     *)
(* point (EC_GROUP_CURVE, EC_CURVE_POW), and two facts about rings           *)
(* (EC_FORD_MUL_LEMMA, FIELD_TWO_NZ).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 210 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecweil_iface = !the_interface;;
let ellport_ecweil_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The constants: a ring monomorphism from F to the function field L, with   *)
(* its values in L.                                                          *)
(* ------------------------------------------------------------------------- *)

let ECFTRANS_KAPPA = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
              (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
      ec_fpoly(f,a1,a2,a3,a4,a6) o poly_const f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_COMPOSE; RING_MONOMORPHISM_POLY_CONST;
      EC_FFIELD_BASICS];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* An identity in an arbitrary ring, for manipulating representations        *)
(* w * h = g (RING_TAC does not work over the function field directly).      *)
(* ------------------------------------------------------------------------- *)

let EC_FORD_MUL_LEMMA = prove
 (`!r a b x y u v:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a x = u /\ ring_mul r b y = v
        ==> ring_mul r (ring_mul r a b) (ring_mul r x y) = ring_mul r u v`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point above every x, over an algebraically closed field.                *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_ABOVE = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> ?y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f a1 x) (a3:A)`;
    `ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[ec_curve] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The components of the group of a nonsingular curve.                       *)
(* ------------------------------------------------------------------------- *)

let EC_GROUP_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6) /\
            group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) = ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6)`,
  ASM_SMT_TAC[EC_GROUP; FUN_EQ_THM; EC_POINTS_NONSINGULAR; ec_nonsingular]);;

(* ------------------------------------------------------------------------- *)
(* The monomorphism of the constants alone.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_FKAPPA = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
              (\c. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  SIMP_TAC[ECFTRANS_KAPPA]);;

(* ------------------------------------------------------------------------- *)
(* The multiples of a point of the curve are on the curve.                   *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_POW = prove
 (`!f a1 a2 a3 a4 a6:A p m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,a1,a2,a3,a4,a6)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`,
  ASM_SMT_TAC[EC_GROUP_CURVE; GROUP_POW; IN]);;

(* ------------------------------------------------------------------------- *)
(* 2 is nonzero in a field of characteristic other than 2.                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_TWO_NZ = prove
 (`!f:A ring. field f /\ ~(ring_char f = 2) ==> ~(ring_of_num f 2 = ring_0 f)`,
  SIMP_TAC[RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_PRIME; PRIME_2]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecweil_iface;;
type_invention_error := ellport_ecweil_tie;;
