(* ========================================================================= *)
(* Codes of the points of a Weierstrass curve by triples of field elements,  *)
(* and the graph of the group law on codes as an explicit case formula.      *)
(*                                                                           *)
(* ec_code k P codes a point P of a curve over a field k by a triple         *)
(* (v,x,y) of elements of k: the point at infinity by (0,0,0) and the affine *)
(* point (x,y) by (1,x,y). The code is injective (EC_CODE_EQ), its first     *)
(* component tells the point at infinity from the affine points              *)
(* (EC_CODE_NONE), its components are in k (EC_CODE_CARRIER), and the        *)
(* quotient x / y of the last two is the coordinate t = x / y of the point,  *)
(* with the value 0 at infinity (EC_CODE_TCOORD). A triple is the code of a  *)
(* point of the curve if and only if it is (0,0,0), or v = 1 and (x,y)       *)
(* satisfies the equation of the curve (EC_CODE_CURVE_CASES).                *)
(*                                                                           *)
(* EC_ADD_CODE_CASES is the graph of the addition of points in terms of      *)
(* codes. For the curve                                                      *)
(*                                                                           *)
(*         y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6                    *)
(*                                                                           *)
(* over a field k, three triples (v1,x1,y1), (v2,x2,y2), (v3,x3,y3) are the  *)
(* codes of P, Q and P + Q for some points P and Q of the curve if and only  *)
(* if one of the following holds:                                            *)
(*                                                                           *)
(*  - the first is (0,0,0), the second is the code of a point of the curve,  *)
(*    and the third is equal to the second;                                  *)
(*  - the same with the first and the second exchanged;                      *)
(*  - v1 = v2 = 1, the points (x1,y1) and (x2,y2) are on the curve, and      *)
(*    either x1 = x2, y1 + y2 + a1 x2 + a3 = 0 and the third is (0,0,0), or  *)
(*    there are w and l in k with                                            *)
(*                                                                           *)
(*         x1 = x2,  (y1 + y2 + a1 x2 + a3) w = 1,                           *)
(*         l (2 y1 + a1 x1 + a3) = 3 x1^2 + 2 a2 x1 + a4 - a1 y1             *)
(*                                                                           *)
(*    (the tangent: P = Q, and P is not its own negative) or                 *)
(*                                                                           *)
(*         (x2 - x1) w = 1,  l (x2 - x1) = y2 - y1                           *)
(*                                                                           *)
(*    (the chord: the x-coordinates are different), and v3 = 1,              *)
(*                                                                           *)
(*         x3 = l^2 + a1 l - a2 - x1 - x2,                                   *)
(*         y3 = -(l + a1) x3 - (y1 - l x1) - a3.                             *)
(*                                                                           *)
(* The conditions are polynomial equations in the nine components, the       *)
(* slope l and the inverse w, joined by "and" and "or": no division and no   *)
(* inequation occurs, and nothing is assumed about the discriminant. These   *)
(* are the formulas of the group law algorithm in J. H. Silverman, The       *)
(* Arithmetic of Elliptic Curves, III.2.3, with the slope as an unknown.     *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmorph.ml";;
needs "Elliptic/nfreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eccode_iface = !the_interface;;
let ellport_eccode_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The code of a point: (0,0,0) for the point at infinity and (1,x,y) for    *)
(* the affine point (x,y).                                                   *)
(* ------------------------------------------------------------------------- *)

let ec_code = define
 `(ec_code (k:A ring) (NONE:(A#A)option) = (ring_0 k,ring_0 k,ring_0 k)) /\
  (ec_code k (SOME(x,y)) = (ring_1 k,x,y))`;;

let EC_CODE_EQ = prove
 (`!(k:A ring) P Q. field k ==> (ec_code k P = ec_code k Q <=> P = Q)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_code; PAIR_EQ;
    option_DISTINCT; option_INJ; FIELD_NONTRIVIAL]);;

let EC_CODE_NONE = prove
 (`!(k:A ring) P.
        field k
        ==> (FST(ec_code k P) = ring_0 k <=> P = NONE) /\
            (FST(ec_code k P) = ring_1 k <=> ~(P = NONE))`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_code; option_DISTINCT;
    FIELD_NONTRIVIAL]);;

let EC_CODE_CARRIER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 P.
        ec_curve (k,a1,a2,a3,a4,a6) P
        ==> ec_code k P IN
            ring_carrier k CROSS ring_carrier k CROSS ring_carrier k`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_code; ec_curve; IN_CROSS;
    RING_0; RING_1]);;

(* The coordinate t = x / y of a point, 0 at infinity, read off the code.    *)

let EC_CODE_TCOORD = prove
 (`!(k:A ring) P.
        nf_ec_tcoord k P =
        ring_div k (FST(SND(ec_code k P))) (SND(SND(ec_code k P)))`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_code; nf_ec_tcoord;
    ring_div; RING_INV_0; RING_MUL_LZERO; RING_0]);;

(* The triples that are codes of points of a given curve.                    *)

let EC_CODE_CURVE_CASES = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 v x y.
        (?P. ec_curve (k,a1,a2,a3,a4,a6) P /\ (v,x,y) = ec_code k P) <=>
        v = ring_0 k /\ x = ring_0 k /\ y = ring_0 k \/
        v = ring_1 k /\ ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; ec_code;
              CONJUNCT1 ec_curve; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum of two affine points. An element with an inverse is not zero, so  *)
(* the equation (y1 + y2 + a1 x2 + a3) w = 1, or (x2 - x1) w = 1, excludes   *)
(* the case in which the sum is the point at infinity, and then any solution *)
(* l of the slope equation gives the sum (EC_ADD_BY_SLOPE).                  *)
(* ------------------------------------------------------------------------- *)

let ECD_INV_NONZERO = prove
 (`!(k:A ring) x w.
        field k /\ w IN ring_carrier k /\ ring_mul k x w = ring_1 k
        ==> ~(x = ring_0 k)`,
  ASM_SMT_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL]);;

let ECD_ADD_AFFINE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2 v3 x3 y3.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x2,y2))
        ==> ((v3,x3,y3) =
             ec_code k
              (ec_add (k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2))) <=>
             x1 = x2 /\
             ring_add k y1
               (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
             ring_0 k /\
             v3 = ring_0 k /\ x3 = ring_0 k /\ y3 = ring_0 k \/
             ?w l. w IN ring_carrier k /\ l IN ring_carrier k /\
                   (x1 = x2 /\
                    ring_mul k
                      (ring_add k y1
                         (ring_add k y2
                            (ring_add k (ring_mul k a1 x2) a3))) w =
                    ring_1 k /\
                    ring_mul k l
                      (ring_add k (ring_mul k (ring_of_num k 2) y1)
                                  (ring_add k (ring_mul k a1 x1) a3)) =
                    ring_sub k
                      (ring_add k
                         (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
                         (ring_add k
                            (ring_mul k (ring_of_num k 2)
                                        (ring_mul k a2 x1)) a4))
                      (ring_mul k a1 y1) \/
                    ring_mul k (ring_sub k x2 x1) w = ring_1 k /\
                    ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1) /\
                   v3 = ring_1 k /\
                   x3 = ring_sub k
                          (ring_add k (ring_pow k l 2) (ring_mul k a1 l))
                          (ring_add k a2 (ring_add k x1 x2)) /\
                   y3 = ring_sub k
                          (ring_neg k
                             (ring_add k
                                (ring_mul k (ring_add k l a1) x3)
                                (ring_sub k y1 (ring_mul k l x1))))
                          a3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_CASES_TAC
     `x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k`
    THENL
     [ASM_SMT_TAC[EC_ADD_EQ_NONE; ec_code];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
    REWRITE_TAC[ec_code; PAIR_EQ] THEN
    ASM_CASES_TAC `x1:A = x2` THENL
     [ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV];
      ASM_SMT_TAC[RING_INV; RING_SUB; FIELD_MUL_RINV; RING_SUB_EQ_0]];
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
     [ASM_SMT_TAC[EC_ADD_EQ_NONE; ec_code];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
    STRIP_TAC THENL
     [UNDISCH_THEN `x1:A = x2` SUBST_ALL_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `x2:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`] EC_ADD_BY_SLOPE) THEN
      ASM_SMT_TAC[ECD_INV_NONZERO; ec_code];
      SUBGOAL_THEN `~(ring_sub k x2 x1:A = ring_0 k)` MP_TAC THENL
       [ASM_SIMP_TAC[ECD_INV_NONZERO];
        ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN(ASSUME_TAC o GSYM)] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`] EC_ADD_BY_SLOPE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ec_code]]]);;

(* ------------------------------------------------------------------------- *)
(* The graph of the group law on codes: the two cases with a point at        *)
(* infinity among the summands, and the case of two affine points.           *)
(* ------------------------------------------------------------------------- *)

let EC_ADD_CODE_CASES = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 v1 x1 y1 v2 x2 y2 v3 x3 y3.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ((?P Q. ec_curve (k,a1,a2,a3,a4,a6) P /\
                    ec_curve (k,a1,a2,a3,a4,a6) Q /\
                    (v1,x1,y1) = ec_code k P /\
                    (v2,x2,y2) = ec_code k Q /\
                    (v3,x3,y3) =
                    ec_code k (ec_add (k,a1,a2,a3,a4,a6) P Q)) <=>
             v1 = ring_0 k /\ x1 = ring_0 k /\ y1 = ring_0 k /\
             (?Q. ec_curve (k,a1,a2,a3,a4,a6) Q /\
                  (v2,x2,y2) = ec_code k Q) /\
             v3 = v2 /\ x3 = x2 /\ y3 = y2 \/
             v2 = ring_0 k /\ x2 = ring_0 k /\ y2 = ring_0 k /\
             (?P. ec_curve (k,a1,a2,a3,a4,a6) P /\
                  (v1,x1,y1) = ec_code k P) /\
             v3 = v1 /\ x3 = x1 /\ y3 = y1 \/
             v1 = ring_1 k /\ v2 = ring_1 k /\
             ec_curve (k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
             ec_curve (k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
             (x1 = x2 /\
              ring_add k y1
                (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
              ring_0 k /\
              v3 = ring_0 k /\ x3 = ring_0 k /\ y3 = ring_0 k \/
              ?w l. w IN ring_carrier k /\ l IN ring_carrier k /\
                    (x1 = x2 /\
                     ring_mul k
                       (ring_add k y1
                          (ring_add k y2
                             (ring_add k (ring_mul k a1 x2) a3))) w =
                     ring_1 k /\
                     ring_mul k l
                       (ring_add k (ring_mul k (ring_of_num k 2) y1)
                                   (ring_add k (ring_mul k a1 x1) a3)) =
                     ring_sub k
                       (ring_add k
                          (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
                          (ring_add k
                             (ring_mul k (ring_of_num k 2)
                                         (ring_mul k a2 x1)) a4))
                       (ring_mul k a1 y1) \/
                     ring_mul k (ring_sub k x2 x1) w = ring_1 k /\
                     ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1) /\
                    v3 = ring_1 k /\
                    x3 = ring_sub k
                           (ring_add k (ring_pow k l 2) (ring_mul k a1 l))
                           (ring_add k a2 (ring_add k x1 x2)) /\
                    y3 = ring_sub k
                           (ring_neg k
                              (ring_add k
                                 (ring_mul k (ring_add k l a1) x3)
                                 (ring_sub k y1 (ring_mul k l x1))))
                           a3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[EC_CODE_CURVE_CASES; LEFT_IMP_EXISTS_THM; FORALL_OPTION_THM;
      FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[ec_code; ec_add; ECD_ADD_AFFINE];
    DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (DISJ_CASES_THEN2 MP_TAC MP_TAC)) THENL
     [STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`NONE:(A#A)option`; `Q:(A#A)option`] THEN
      ASM_REWRITE_TAC[ec_code; CONJUNCT1 ec_curve; CONJUNCT1 ec_add];
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`P:(A#A)option`; `NONE:(A#A)option`] THEN
      ASM_REWRITE_TAC[ec_code; CONJUNCT1 ec_curve;
                      CONJUNCT1(CONJUNCT2 ec_add)];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      MP_TAC(SPEC_ALL ECD_ADD_AFFINE) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[ec_code]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eccode_iface;;
type_invention_error := ellport_eccode_tie;;
