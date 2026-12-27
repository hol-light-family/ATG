(* ========================================================================= *)
(* The cubic algebra K = k[t]/(f) for f = t^3 + a t^2 + b t + c (cubic_ring  *)
(* of descent2.ml): the base ring embeds in it (CUBIC_RING_EMBEDDING), and   *)
(* if k is a field in which f has no root then K is a field                  *)
(* (CUBIC_RING_FIELD).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 24 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/descent2.ml";;
needs "Elliptic/ectorsion.ml";;
needs "ANT/sunits.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mordellweil_iface = !the_interface;;
let ellport_mordellweil_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The base ring embeds in the cubic algebra.                                *)
(* ------------------------------------------------------------------------- *)

let CUBIC_RING_EMBEDDING = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_monomorphism (r,cubic_ring r (a,b,c))
                              (\u. (u,ring_0 r,ring_0 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
               FORALL_IN_IMAGE; CUBIC_RING_CLAUSES; RING_0; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* If t^3 + a t^2 + b t + c has no root in the field k then K is a field.    *)
(* ------------------------------------------------------------------------- *)

(* A nonzero linear element u = u0 + u1 theta is a unit: u times             *)
(* u0^2 - a u0 u1 + b u1^2 + (a u1^2 - u0 u1) theta + u1^2 theta^2 is        *)
(* N = u0^3 - a u0^2 u1 + b u0 u1^2 - c u1^3, which is u0^3 if u1 = 0 and    *)
(* -u1^3 f(-u0/u1) otherwise.                                                *)

let CUBIC_RING_LINEAR_UNIT = prove
 (`!f a b c u0 u1:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        (!x. x IN ring_carrier f
             ==> ~(ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a (ring_pow f x 2))
                                (ring_add f (ring_mul f b x) c)) =
                   ring_0 f)) /\
        u0 IN ring_carrier f /\ u1 IN ring_carrier f /\
        ~(u0 = ring_0 f /\ u1 = ring_0 f)
        ==> ring_unit (cubic_ring f (a,b,c)) (u0,u1,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `n = ring_sub f
         (ring_add f
           (ring_sub f (ring_pow f u0 3)
                       (ring_mul f a (ring_mul f (ring_pow f u0 2) u1)))
           (ring_mul f b (ring_mul f u0 (ring_pow f u1 2))))
         (ring_mul f c (ring_pow f u1 3)):A` THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(n:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_CASES_TAC `u1:A = ring_0 f` THENL
     [SUBGOAL_THEN `n = ring_pow f u0 3:A` SUBST1_TAC THENL
       [RING_TAC;
        ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?v:A. v IN ring_carrier f /\ ring_mul f u1 v = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_neg f (ring_mul f u0 v):A`) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:A. d IN ring_carrier f /\ ring_mul f n d = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_unit; CUBIC_RING_CLAUSES; RING_0] THEN
  EXISTS_TAC
   `(ring_mul f d (ring_add f (ring_sub f (ring_pow f u0 2)
                                          (ring_mul f a (ring_mul f u0 u1)))
                              (ring_mul f b (ring_pow f u1 2))),
     ring_mul f d (ring_sub f (ring_mul f a (ring_pow f u1 2))
                              (ring_mul f u0 u1)),
     ring_mul f d (ring_pow f u1 2)):A#A#A` THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_MUL; RING_POW;
               PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

(* If u2 <> 0 then u = u0 + u1 theta + u2 theta^2 times                      *)
(* (a u2 - u1) + u2 theta is the linear element m0 + m1 theta, where         *)
(* u2^3 f((u1 - a u2)/u2) = -(m1 (u1 - a u2) + m0 u2), so m0 + m1 theta is   *)
(* nonzero, hence a unit, and so is u.                                       *)

let CUBIC_RING_FIELD = prove
 (`!f a b c:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        (!x. x IN ring_carrier f
             ==> ~(ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a (ring_pow f x 2))
                                (ring_add f (ring_mul f b x) c)) = ring_0 f))
        ==> field(cubic_ring f (a,b,c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN ASM_MESON_TAC[field];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `u1:A`; `u2:A`] THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `u2:A = ring_0 f` THENL
   [ASM_SMT_TAC[CUBIC_RING_LINEAR_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `m0 = ring_sub f (ring_sub f (ring_mul f a (ring_mul f u0 u2))
                                (ring_mul f u0 u1))
                    (ring_mul f c (ring_pow f u2 2)):A` THEN
  ABBREV_TAC
   `m1 = ring_sub f
          (ring_sub f (ring_add f (ring_mul f u0 u2)
                                  (ring_mul f a (ring_mul f u1 u2)))
                      (ring_pow f u1 2))
          (ring_mul f b (ring_pow f u2 2)):A` THEN
  SUBGOAL_THEN `(m0:A) IN ring_carrier f /\ (m1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m0"; "m1"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m0:A = ring_0 f /\ m1 = ring_0 f)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `?v:A. v IN ring_carrier f /\ ring_mul f u2 v = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mul f (ring_sub f u1 (ring_mul f a u2)) v:A`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (cubic_ring f (a,b,c)) (u0,u1,u2)
      (ring_sub f (ring_mul f a u2) u1,u2,ring_0 f) =
    (m0,m1,ring_0 f):A#A#A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_MUL_EQ; CUBIC_RING_CLAUSES; RING_SUB; RING_MUL; RING_0;
    CUBIC_RING_LINEAR_UNIT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mordellweil_iface;;
type_invention_error := ellport_mordellweil_tie;;
