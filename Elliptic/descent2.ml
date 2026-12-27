(* ========================================================================= *)
(* The cubic algebra of the 2-descent on an elliptic curve                   *)
(* y^2 = f(x) = x^3 + a x^2 + b x + c, and doubling with a given tangent     *)
(* slope.                                                                    *)
(*                                                                           *)
(* The cubic algebra K = k[t]/(f) is cubic_ring k (a,b,c), the triples       *)
(* (u0,u1,u2) standing for u0 + u1 theta + u2 theta^2 (CUBIC_RING,           *)
(* CUBIC_RING_CLAUSES). EC_DESCENT2_HALVE_DOUBLE gives the double of a point *)
(* (x1,y1) with 2 y1 <> 0 from a slope m with 2 m y1 = 3 x1^2 + 2 a x1 + b,  *)
(* over any field.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 17 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mwheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_descent2_iface = !the_interface;;
let ellport_descent2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cubic algebra k[t]/(t^3 + a t^2 + b t + c).                           *)
(* ------------------------------------------------------------------------- *)

(* The ring r[t]/(t^3 + a t^2 + b t + c), represented as triples (u0,u1,u2)  *)
(* standing for u0 + u1 theta + u2 theta^2, theta the class of t. With       *)
(* p3 = u1 v2 + u2 v1 and p4 = u2 v2 the product reduces by                  *)
(* theta^3 = -a theta^2 - b theta - c and                                    *)
(* theta^4 = (a^2 - b) theta^2 + (a b - c) theta + a c.                      *)

let cubic_ring = new_definition
 `cubic_ring (r:A ring) (a:A,b:A,c:A) =
        ring(ring_carrier r CROSS ring_carrier r CROSS ring_carrier r,
             (ring_0 r,ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r,ring_0 r),
             (\(u0,u1,u2). ring_neg r u0,ring_neg r u1,ring_neg r u2),
             (\(u0,u1,u2) (v0,v1,v2).
                ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2),
             (\(u0,u1,u2) (v0,v1,v2).
                ring_add r
                 (ring_sub r (ring_mul r u0 v0)
                   (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r (ring_add r (ring_mul r u0 v1) (ring_mul r u1 v0))
                   (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_mul r a b) c)
                             (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r
                   (ring_add r (ring_add r (ring_mul r u0 v2)
                                           (ring_mul r u1 v1))
                               (ring_mul r u2 v0))
                   (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_pow r a 2) b)
                             (ring_mul r u2 v2))))`;;

let CUBIC_RING = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_carrier(cubic_ring r (a,b,c)) =
            ring_carrier r CROSS ring_carrier r CROSS ring_carrier r /\
            ring_0(cubic_ring r (a,b,c)) = (ring_0 r,ring_0 r,ring_0 r) /\
            ring_1(cubic_ring r (a,b,c)) = (ring_1 r,ring_0 r,ring_0 r) /\
            ring_neg(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2). ring_neg r u0,ring_neg r u1,ring_neg r u2) /\
            ring_add(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2) (v0,v1,v2).
                 ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2) /\
            ring_mul(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2) (v0,v1,v2).
                ring_add r
                 (ring_sub r (ring_mul r u0 v0)
                   (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r (ring_add r (ring_mul r u0 v1) (ring_mul r u1 v0))
                   (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_mul r a b) c)
                             (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r
                   (ring_add r (ring_add r (ring_mul r u0 v2)
                                           (ring_mul r u1 v1))
                               (ring_mul r u2 v0))
                   (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_pow r a 2) b)
                             (ring_mul r u2 v2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl cubic_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM cubic_ring] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC;
    ASM_SMT_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]]);;

let CUBIC_RING_CLAUSES = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> (!u0 u1 u2. (u0,u1,u2) IN ring_carrier(cubic_ring r (a,b,c)) <=>
                        u0 IN ring_carrier r /\ u1 IN ring_carrier r /\
                        u2 IN ring_carrier r) /\
            ring_0(cubic_ring r (a,b,c)) = (ring_0 r,ring_0 r,ring_0 r) /\
            ring_1(cubic_ring r (a,b,c)) = (ring_1 r,ring_0 r,ring_0 r) /\
            (!u0 u1 u2. ring_neg(cubic_ring r (a,b,c)) (u0,u1,u2) =
                        (ring_neg r u0,ring_neg r u1,ring_neg r u2)) /\
            (!u0 u1 u2 v0 v1 v2.
                ring_add(cubic_ring r (a,b,c)) (u0,u1,u2) (v0,v1,v2) =
                (ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2)) /\
            (!u0 u1 u2 v0 v1 v2.
                ring_mul(cubic_ring r (a,b,c)) (u0,u1,u2) (v0,v1,v2) =
                (ring_add r
                  (ring_sub r (ring_mul r u0 v0)
                    (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                 ring_add r
                  (ring_sub r (ring_add r (ring_mul r u0 v1)
                                          (ring_mul r u1 v0))
                    (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_sub r (ring_mul r a b) c)
                              (ring_mul r u2 v2)),
                 ring_add r
                  (ring_sub r
                    (ring_add r (ring_add r (ring_mul r u0 v2)
                                            (ring_mul r u1 v1))
                                (ring_mul r u2 v0))
                    (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_sub r (ring_pow r a 2) b)
                              (ring_mul r u2 v2))))`,
  SIMP_TAC[CUBIC_RING; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Doubling on y^2 = x^3 + a x^2 + b x + c with a given tangent slope m.     *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_HALVE_DOUBLE = prove
 (`!f a b c x1 y1 m:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        m IN ring_carrier f /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f m (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                               b)
        ==> ec_add(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(ring_sub f (ring_pow f m 2)
                   (ring_add f a (ring_mul f (ring_of_num f 2) x1)),
                 ring_neg f
                  (ring_add f
                    (ring_mul f m
                      (ring_sub f
                        (ring_sub f (ring_pow f m 2)
                          (ring_add f a (ring_mul f (ring_of_num f 2) x1)))
                        x1))
                    y1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`; `c:A`;
                 `x1:A`; `y1:A`; `x1:A`; `y1:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  STRIP_TAC THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `k:A = m` SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_mul f (ring_of_num f 2) y1:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_descent2_iface;;
type_invention_error := ellport_descent2_tie;;
