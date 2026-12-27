(* ========================================================================= *)
(* The exchange of s and t on the Fermat quartic s^4 + t^4 = 1, and its      *)
(* effect on the maps to the elliptic curves                                 *)
(*                                                                           *)
(*      A : y^2 = x^3 + 4 x          and          E : y^2 = x^3 - x.         *)
(*                                                                           *)
(* Over a field of characteristic not 2, for a point (s,t) of the quartic    *)
(* with s t nonzero, and with alpha32, beta32, psi for fermat_alpha32,       *)
(* fermat_beta32, fermat_psi:                                                *)
(*                                                                           *)
(*      alpha32(t,s) = -beta32(s,t) + (2,4)        in A,                     *)
(*      psi(t,s)     = -psi(s,t) + (1,0)           in E                      *)
(*                                                                           *)
(* (FERMAT_ALPHA32_SWAP, FERMAT_PSI_SWAP), and the last in coordinates       *)
(* (FERMAT_PSI_SWAP_EXPLICIT): if psi(s,t) = (x,y) then x is not 1 and       *)
(* psi(t,s) = ((x + 1)/(x - 1), 2 y/(x - 1)^2). Here (2,4) is a point of     *)
(* order 4 of A and (1,0) is a point of order 2 of E.                        *)
(*                                                                           *)
(* Over the complex numbers the quartic is the modular curve Y_0(64) in its  *)
(* theta model, and the exchange of s and t is its Fricke involution         *)
(* z |-> -1/(64 z); the statements then say that the modular parametrization *)
(* f of A = X_0(32) and its lift psi to E satisfy f o w_32 = -f + (2,4) and  *)
(* psi o w_64 = -psi + (1,0).                                                *)
(*                                                                           *)
(* The sums are computed by the chord law (Silverman, The Arithmetic of      *)
(* Elliptic Curves, III.2.3); every coordinate is then an identity between   *)
(* rational functions of s and t modulo s^4 + t^4 = 1. For the Fricke        *)
(* involution on modular parametrizations and on Heegner points see Gross,   *)
(* Heegner points on X_0(N).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 11 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecisog.ml";;
needs "Elliptic/fermat_quartic.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_fermat_fricke_iface = !the_interface;;
let ellport_fermat_fricke_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The chord law with a given slope: if x1 and x2 are different and          *)
(* l (x2 - x1) = y2 - y1 then (x1,y1) + (x2,y2) = (x3,y3), where             *)
(*                                                                           *)
(*   x3 = l^2 + a1 l - a2 - x1 - x2,   y3 = -(l + a1) x3 - (y1 - l x1) - a3. *)
(* ------------------------------------------------------------------------- *)

let FERMAT_FRICKE_CHORD = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3 l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2) /\ l IN ring_carrier f /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x2)) /\
        y3 = ring_sub f
              (ring_neg f
                (ring_add f (ring_mul f (ring_add f l a1) x3)
                            (ring_sub f y1 (ring_mul f l x1))))
              a3
        ==> ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3)`,
  ASM_SMT_TAC[EC_ADD_BY_SLOPE]);;

(* ------------------------------------------------------------------------- *)
(* alpha32(t,s) = -beta32(s,t) + (2,4). Let beta32(s,t) = (x,y), so that     *)
(* x = 2 (1 + t)/(1 - t) and y = 4 s^2/(1 - t)^2. Then x - 2 = 4 t/(1 - t)   *)
(* is not 0, the chord through (x,-y) and (2,4) has the slope                *)
(*                                                                           *)
(*   l = -((1 - t)^2 + s^2)/(t (1 - t)),                                     *)
(*                                                                           *)
(* and modulo s^4 + t^4 = 1                                                  *)
(*                                                                           *)
(*   l^2 - x - 2 = 2 t^2/(1 - s^2),                                          *)
(*   -(l (2 t^2/(1 - s^2) - x) - y) = 4 t/(1 - s^2),                         *)
(*                                                                           *)
(* which are the coordinates of alpha32(t,s).                                *)
(* ------------------------------------------------------------------------- *)

let FERMAT_ALPHA32_SWAP = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t)
        ==> fermat_alpha32 k (t,s) =
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
             (ec_neg (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                     (fermat_beta32 k (s,t)))
             (SOME(ring_of_num k 2,ring_of_num k 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL EC_X3_PLUS_4X_TORSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_of_num k 4:A`; `ring_0 k:A`;
                 `fermat_beta32 k (s:A,t)`] EC_CURVE_NEG) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_OF_NUM; FERMAT_BETA32_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[fermat_alpha32; fermat_beta32; ec_neg] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fermat_point]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FERMAT_FRICKE_CHORD THEN
  EXISTS_TAC
   `ring_div k
     (ring_neg k (ring_add k (ring_pow k (ring_sub k (ring_1 k) t) 2)
                             (ring_pow k s 2)))
     (ring_mul k t (ring_sub k (ring_1 k) t)):A` THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `~(ring_mul k (ring_of_num k 2) (ring_mul k (ring_of_num k 2) t):A =
        ring_0 k)`
    MP_TAC THENL
     [NONZERO_TAC; REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN INV_RING_TAC];
    RING_CARRIER_TAC;
    INV_RING_TAC;
    INV_RING_TAC;
    INV_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* psi(t,s) in coordinates. Two identities of fractions with nonzero         *)
(* denominators b, d, g: for x = c/d other than 1 and y = -e/g,              *)
(*                                                                           *)
(*   a/b = (x + 1)/(x - 1)       if  a (c - d) = (c + d) b,                  *)
(*   -a/b = 2 y/(x - 1)^2        if  a (c - d)^2 g = 2 e b d^2.              *)
(*                                                                           *)
(* They are used with (x,y) = psi(s,t), the left sides being the coordinates *)
(* of psi(t,s); the two conditions are then identities between polynomials   *)
(* in s and t modulo s^4 + t^4 = 1. That x is not 1 is FERMAT_PSI_X_ZERO.    *)
(* ------------------------------------------------------------------------- *)

let FERMAT_FRICKE_MOEBIUS_X = prove
 (`!f a b c d:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f) /\
        ~(ring_div f c d = ring_1 f) /\
        ring_mul f a (ring_sub f c d) = ring_mul f (ring_add f c d) b
        ==> ring_div f a b =
            ring_div f (ring_add f (ring_div f c d) (ring_1 f))
                       (ring_sub f (ring_div f c d) (ring_1 f))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_DIV; RING_1];
    INV_RING_TAC]);;

let FERMAT_FRICKE_MOEBIUS_Y = prove
 (`!f a b c d e g:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        e IN ring_carrier f /\ g IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f) /\ ~(g = ring_0 f) /\
        ~(ring_div f c d = ring_1 f) /\
        ring_mul f (ring_mul f a (ring_pow f (ring_sub f c d) 2)) g =
        ring_mul f (ring_mul f (ring_of_num f 2) e)
                   (ring_mul f b (ring_pow f d 2))
        ==> ring_neg f (ring_div f a b) =
            ring_div f
             (ring_mul f (ring_of_num f 2) (ring_neg f (ring_div f e g)))
             (ring_pow f (ring_sub f (ring_div f c d) (ring_1 f)) 2)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_NONZERO; RING_SUB_EQ_0; RING_DIV; RING_1; RING_SUB];
    INV_RING_TAC]);;

let FERMAT_PSI_SWAP_EXPLICIT = prove
 (`!(k:A ring) s t x y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t) /\
        fermat_psi k (s,t) = SOME(x,y)
        ==> ~(x = ring_1 k) /\
            fermat_psi k (t,s) =
            SOME(ring_div k (ring_add k x (ring_1 k))
                            (ring_sub k x (ring_1 k)),
                 ring_div k (ring_mul k (ring_of_num k 2) y)
                            (ring_pow k (ring_sub k x (ring_1 k)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_PSI_X_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fermat_point]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [fermat_psi]) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[fermat_psi; option_INJ; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FERMAT_FRICKE_MOEBIUS_X;
    MATCH_MP_TAC FERMAT_FRICKE_MOEBIUS_Y] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY RING_CARRIER_TAC THEN TRY NONZERO_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* On E, for a point (x,y) with x other than 1: -(x,y) + (1,0) =             *)
(* ((x + 1)/(x - 1), 2 y/(x - 1)^2), the translation by the point (1,0) of   *)
(* order 2 applied to (x,-y). Hence psi(t,s) = -psi(s,t) + (1,0).            *)
(* ------------------------------------------------------------------------- *)

let FERMAT_FRICKE_NEG_TRANSLATE = prove
 (`!(f:A ring) x y.
        field f /\
        ec_curve
         (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
         (SOME(x,y)) /\
        ~(x = ring_1 f)
        ==> ec_add
             (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
             (ec_neg
               (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
               (SOME(x,y)))
             (SOME(ring_1 f,ring_0 f)) =
            SOME(ring_div f (ring_add f x (ring_1 f))
                            (ring_sub f x (ring_1 f)),
                 ring_div f (ring_mul f (ring_of_num f 2) y)
                            (ring_pow f (ring_sub f x (ring_1 f)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  ASM_SIMP_TAC[ec_neg; RING_MUL_LZERO; RING_ADD_RZERO; RING_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A`; `ring_neg f y:A`]
        EC_X3_MINUS_X_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN FIELD_TAC);;

let FERMAT_PSI_SWAP = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t)
        ==> fermat_psi k (t,s) =
            ec_add
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
             (ec_neg
               (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
               (fermat_psi k (s,t)))
             (SOME(ring_1 k,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_PSI_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?x y:A. fermat_psi k (s,t) = SOME(x,y)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[fermat_psi] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FERMAT_PSI_SWAP_EXPLICIT) THEN
  ASM_SMT_TAC[FERMAT_FRICKE_NEG_TRANSLATE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_fermat_fricke_iface;;
type_invention_error := ellport_fermat_fricke_tie;;
