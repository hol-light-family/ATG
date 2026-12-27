(* ========================================================================= *)
(* The Fermat quartic s^4 + t^4 = 1 over a field k and its maps to the       *)
(* elliptic curves                                                           *)
(*                                                                           *)
(*      A : y^2 = x^3 + 4 x          and          E : y^2 = x^3 - x.         *)
(*                                                                           *)
(* fermat_point k (s,t): (s,t) is a point over k of the affine curve         *)
(* s^4 + t^4 = 1 with s t nonzero. Over the complex numbers this curve is    *)
(* the modular curve Y_0(64) in its theta model, and its quotient by         *)
(* t |-> -t is Y_0(32).                                                      *)
(* fermat_alpha32 k (s,t) and fermat_beta32 k (s,t) are points of A: the     *)
(* images of (s,t) under the two degeneracy maps X_0(64) -> X_0(32) = A      *)
(* (z |-> z and z |-> 2 z on the upper half plane).                          *)
(* fermat_psi k (s,t) is a point of E, and                                   *)
(*      phihat(fermat_psi) = fermat_alpha32 + fermat_beta32                  *)
(* for the 2-isogeny phihat : E -> A (ec_isog2 k (0,-1)). That relation and  *)
(* the effect of exchanging s and t on the three maps are the subjects of    *)
(* Elliptic/fermat_isogeny.ml and Elliptic/fermat_fricke.ml.                 *)
(*                                                                           *)
(* In coordinates                                                            *)
(*      alpha32 = (2 s^2 / (1 - t^2), 4 s / (1 - t^2)),                      *)
(*      beta32  = (2 (1 + t) / (1 - t), 4 s^2 / (1 - t)^2),                  *)
(*      psi     = (NX / (t^2 (t - 1)), -NY / (t^3 (t - 1))),                 *)
(*      NX = s^3 - s^2 - (t^2 - 1) s + t^3 - 1,                              *)
(*      NY = (t + 2) (s^3 - s^2) - (t^3 - t - 2) s                           *)
(*           + (2 t^3 + 3 t^2 + 3 t + 2) (t - 1).                            *)
(*                                                                           *)
(* This file has, for every field k (with 2 nonzero where it is divided by   *)
(* or where the curves have to be nonsingular):                              *)
(*  - the symmetry of the quartic under the exchange of s and t              *)
(*    (FERMAT_POINT_SWAP);                                                   *)
(*  - the units on the quartic: 1 - t, 1 + t, 1 + t^2, the same in s, and    *)
(*    s^2 + 1 - t^2, 1 - t^2 - s^2, t^2 + 1 - s^2, 1 + t^2 + s^2             *)
(*    (FERMAT_POINT_UNITS, FERMAT_POINT_MIXED_UNITS);                        *)
(*  - the three points lie on their curves (FERMAT_ALPHA32_CURVE,            *)
(*    FERMAT_BETA32_CURVE, FERMAT_PSI_CURVE);                                *)
(*  - where psi meets the points of order 2 of E: (0,0) on s = 1 + t,        *)
(*    (-1,0) on s = t - 1, never (1,0) (FERMAT_PSI_X_ZERO);                  *)
(*  - alpha32 and psi commute with homomorphisms of fields                   *)
(*    (FERMAT_ALPHA32_MAP, FERMAT_PSI_MAP);                                  *)
(*  - the curves: E and A are nonsingular, phihat is a homomorphism E -> A   *)
(*    with kernel {O, (0,0)} (EC_X3_MINUS_X_ISOG2); the double of the point  *)
(*    (2,4) of A is (0,0), of order 2, and (1,0) is a point of order 2 of E  *)
(*    with phihat(1,0) = (0,0) (EC_X3_PLUS_4X_TORSION); the translation by   *)
(*    (1,0) on E is (x,y) |-> ((x + 1) / (x - 1), -2 y / (x - 1)^2)          *)
(*    (EC_X3_MINUS_X_TRANSLATE).                                             *)
(*                                                                           *)
(* Each statement about the quartic is an identity of rational functions     *)
(* whose denominators are units, that is, after clearing them, a polynomial  *)
(* identity modulo s^4 + t^4 - 1. For the 2-isogeny see Silverman and Tate,  *)
(* Rational Points on Elliptic Curves, III.4-5.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 36 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecisog.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_fermat_quartic_iface = !the_interface;;
let ellport_fermat_quartic_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The quartic and the three maps.                                           *)
(* ------------------------------------------------------------------------- *)

let fermat_point = new_definition
 `fermat_point (k:A ring) (s:A,t:A) <=>
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ring_add k (ring_pow k s 4) (ring_pow k t 4) = ring_1 k /\
        ~(s = ring_0 k) /\ ~(t = ring_0 k)`;;

let fermat_alpha32 = new_definition
 `fermat_alpha32 (k:A ring) (s:A,t:A) =
        SOME(ring_div k (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                        (ring_sub k (ring_1 k) (ring_pow k t 2)),
             ring_div k (ring_mul k (ring_of_num k 4) s)
                        (ring_sub k (ring_1 k) (ring_pow k t 2)))`;;

let fermat_beta32 = new_definition
 `fermat_beta32 (k:A ring) (s:A,t:A) =
        SOME(ring_div k
              (ring_mul k (ring_of_num k 2) (ring_add k (ring_1 k) t))
              (ring_sub k (ring_1 k) t),
             ring_div k (ring_mul k (ring_of_num k 4) (ring_pow k s 2))
                        (ring_pow k (ring_sub k (ring_1 k) t) 2))`;;

let fermat_psi = new_definition
 `fermat_psi (k:A ring) (s:A,t:A) =
        SOME(ring_div k
              (ring_sub k
                (ring_add k
                  (ring_sub k
                    (ring_sub k (ring_pow k s 3) (ring_pow k s 2))
                    (ring_mul k (ring_sub k (ring_pow k t 2) (ring_1 k)) s))
                  (ring_pow k t 3))
                (ring_1 k))
              (ring_mul k (ring_pow k t 2) (ring_sub k t (ring_1 k))),
             ring_neg k
              (ring_div k
                (ring_add k
                  (ring_sub k
                    (ring_mul k
                      (ring_add k t (ring_of_num k 2))
                      (ring_sub k (ring_pow k s 3) (ring_pow k s 2)))
                    (ring_mul k
                      (ring_sub k (ring_sub k (ring_pow k t 3) t)
                                  (ring_of_num k 2))
                      s))
                  (ring_mul k
                    (ring_add k
                      (ring_mul k (ring_of_num k 2) (ring_pow k t 3))
                      (ring_add k
                        (ring_mul k (ring_of_num k 3) (ring_pow k t 2))
                        (ring_add k (ring_mul k (ring_of_num k 3) t)
                                    (ring_of_num k 2))))
                    (ring_sub k t (ring_1 k))))
                (ring_mul k (ring_pow k t 3) (ring_sub k t (ring_1 k)))))`;;

(* ------------------------------------------------------------------------- *)
(* A symmetry of the quartic: the exchange of s and t.                       *)
(* ------------------------------------------------------------------------- *)

let FERMAT_POINT_SWAP = prove
 (`!(k:A ring) s t. fermat_point k (t,s) <=> fermat_point k (s,t)`,
  ASM_SMT_TAC[fermat_point; RING_ADD_SYM; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Units. On the quartic (1 - t) (1 + t) (1 + t^2) = s^4 is nonzero, and     *)
(* the same with s and t exchanged; if 2 is nonzero then so are              *)
(*      (s^2 + 1 - t^2) (1 - t^2 - s^2) = -2 t^2 (1 - t^2),                  *)
(*      (t^2 + 1 - s^2) (1 + t^2 + s^2) = 2 t^2 (1 + t^2).                   *)
(* ------------------------------------------------------------------------- *)

let FQ_UNITS_HALF = prove
 (`!(k:A ring) s t.
        field k /\ fermat_point k (s,t)
        ==> ~(ring_sub k (ring_1 k) t = ring_0 k) /\
            ~(ring_add k (ring_1 k) t = ring_0 k) /\
            ~(ring_add k (ring_1 k) (ring_pow k t 2) = ring_0 k) /\
            ~(ring_sub k (ring_1 k) (ring_pow k t 2) = ring_0 k) /\
            ~(ring_sub k t (ring_1 k) = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fermat_point] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_pow k s 4:A = ring_0 k)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p1 \/ p2 \/ p3 \/ p4 \/ p5 ==> a)
    ==> ~a ==> ~p1 /\ ~p2 /\ ~p3 /\ ~p4 /\ ~p5`) THEN
  STRIP_TAC THEN RING_TAC);;

let FERMAT_POINT_UNITS = prove
 (`!(k:A ring) s t.
        field k /\ fermat_point k (s,t)
        ==> ~(ring_sub k (ring_1 k) t = ring_0 k) /\
            ~(ring_add k (ring_1 k) t = ring_0 k) /\
            ~(ring_add k (ring_1 k) (ring_pow k t 2) = ring_0 k) /\
            ~(ring_sub k (ring_1 k) (ring_pow k t 2) = ring_0 k) /\
            ~(ring_sub k t (ring_1 k) = ring_0 k) /\
            ~(ring_sub k (ring_1 k) s = ring_0 k) /\
            ~(ring_add k (ring_1 k) s = ring_0 k) /\
            ~(ring_add k (ring_1 k) (ring_pow k s 2) = ring_0 k) /\
            ~(ring_sub k (ring_1 k) (ring_pow k s 2) = ring_0 k) /\
            ~(ring_sub k s (ring_1 k) = ring_0 k)`,
  ASM_SMT_TAC[FQ_UNITS_HALF; FERMAT_POINT_SWAP]);;

(* For a point of the quartic over a field, given by two assumptions         *)
(* field k and fermat_point k (s,t): the units of FERMAT_POINT_UNITS and     *)
(* the clauses of fermat_point become assumptions, in place of the second.   *)

let FQ_UNITS_TAC : tactic =
  FIRST_ASSUM(fun fth -> FIRST_X_ASSUM(fun pth ->
    STRIP_ASSUME_TAC(MATCH_MP FERMAT_POINT_UNITS (CONJ fth pth)) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [fermat_point] pth)));;

let FERMAT_POINT_MIXED_UNITS = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t)
        ==> ~(ring_sub k (ring_add k (ring_pow k s 2) (ring_1 k))
                         (ring_pow k t 2) = ring_0 k) /\
            ~(ring_sub k (ring_sub k (ring_1 k) (ring_pow k t 2))
                         (ring_pow k s 2) = ring_0 k) /\
            ~(ring_sub k (ring_add k (ring_pow k t 2) (ring_1 k))
                         (ring_pow k s 2) = ring_0 k) /\
            ~(ring_add k (ring_add k (ring_1 k) (ring_pow k t 2))
                         (ring_pow k s 2) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FQ_UNITS_TAC THEN
  SUBGOAL_THEN
   `~(ring_mul k (ring_of_num k 2)
        (ring_mul k (ring_pow k t 2)
                    (ring_sub k (ring_1 k) (ring_pow k t 2))):A = ring_0 k) /\
    ~(ring_mul k (ring_of_num k 2)
        (ring_mul k (ring_pow k t 2)
                    (ring_add k (ring_1 k) (ring_pow k t 2))):A = ring_0 k)`
  MP_TAC THENL [CONJ_TAC THEN NONZERO_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p1 \/ p2 ==> a) /\ (p3 \/ p4 ==> b)
    ==> ~a /\ ~b ==> ~p1 /\ ~p2 /\ ~p3 /\ ~p4`) THEN
  CONJ_TAC THEN STRIP_TAC THEN RING_TAC);;

(* The same when 2 is nonzero (a third assumption), to be used before        *)
(* FQ_UNITS_TAC: the units of FERMAT_POINT_MIXED_UNITS become assumptions.   *)

let FQ_MIXED_UNITS_TAC : tactic =
  FIRST_ASSUM(fun fth -> FIRST_ASSUM(fun tth -> FIRST_ASSUM(fun pth ->
    STRIP_ASSUME_TAC
     (MATCH_MP FERMAT_POINT_MIXED_UNITS (CONJ fth (CONJ tth pth))))));;

(* ------------------------------------------------------------------------- *)
(* The three points lie on the curves A and E.                               *)
(* ------------------------------------------------------------------------- *)

let FERMAT_ALPHA32_CURVE = prove
 (`!(k:A ring) s t.
        field k /\ fermat_point k (s,t)
        ==> ec_curve (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                     (fermat_alpha32 k (s,t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FQ_UNITS_TAC THEN
  REWRITE_TAC[fermat_alpha32; ec_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INV_RING_TAC);;

let FERMAT_BETA32_CURVE = prove
 (`!(k:A ring) s t.
        field k /\ fermat_point k (s,t)
        ==> ec_curve (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                     (fermat_beta32 k (s,t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FQ_UNITS_TAC THEN
  REWRITE_TAC[fermat_beta32; ec_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INV_RING_TAC);;

let FERMAT_PSI_CURVE = prove
 (`!(k:A ring) s t.
        field k /\ fermat_point k (s,t)
        ==> ec_curve
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
             (fermat_psi k (s,t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FQ_UNITS_TAC THEN
  REWRITE_TAC[fermat_psi; ec_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INV_RING_TAC);;

(* In a field: if x - c = (p - q)^2 u / d with u and d nonzero, then x = c   *)
(* exactly when p = q; if x - c = n / d with n and d nonzero, then x is not  *)
(* c.                                                                        *)

let FQ_EQ_VIA_SQUARE = prove
 (`!(k:A ring) x c p q u d.
        field k /\ x IN ring_carrier k /\ c IN ring_carrier k /\
        p IN ring_carrier k /\ q IN ring_carrier k /\
        u IN ring_carrier k /\ d IN ring_carrier k /\
        ~(u = ring_0 k) /\ ~(d = ring_0 k) /\
        ring_sub k x c =
        ring_div k (ring_mul k (ring_pow k (ring_sub k p q) 2) u) d
        ==> (x = c <=> p = q)`,
  ASM_SMT_TAC[RING_SUB_EQ_0; RING_SUB; FIELD_DIV_EQ_0; FIELD_MUL_EQ_0;
    FIELD_POW_EQ_0; RING_MUL; RING_POW]);;

let FQ_NE_VIA_DIV = prove
 (`!(k:A ring) x c n d.
        field k /\ x IN ring_carrier k /\ c IN ring_carrier k /\
        n IN ring_carrier k /\ d IN ring_carrier k /\
        ~(n = ring_0 k) /\ ~(d = ring_0 k) /\
        ring_sub k x c = ring_div k n d
        ==> ~(x = c)`,
  ASM_SMT_TAC[RING_SUB_EQ_0; FIELD_DIV_EQ_0]);;

let FERMAT_PSI_X_ZERO = prove
 (`!(k:A ring) s t x y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t) /\
        fermat_psi k (s,t) = SOME(x,y)
        ==> (x = ring_0 k <=> s = ring_add k (ring_1 k) t) /\
            (x = ring_neg k (ring_1 k) <=> s = ring_sub k t (ring_1 k)) /\
            ~(x = ring_1 k)`,
  let side_tac =
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    (NONZERO_TAC ORELSE INV_RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FQ_MIXED_UNITS_TAC THEN FQ_UNITS_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [fermat_psi]) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FQ_EQ_VIA_SQUARE THEN MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_sub k (ring_add k (ring_pow k s 2) (ring_1 k))
                  (ring_pow k t 2):A`;
      `ring_mul k (ring_of_num k 2)
        (ring_mul k (ring_pow k t 2)
                    (ring_sub k (ring_1 k) (ring_pow k t 2))):A`] THEN
    side_tac;
    MATCH_MP_TAC FQ_EQ_VIA_SQUARE THEN MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_mul k (ring_sub k s (ring_1 k))
                  (ring_add k (ring_1 k) (ring_pow k s 2)):A`;
      `ring_mul k (ring_pow k t 4) (ring_sub k t (ring_1 k)):A`] THEN
    side_tac;
    MATCH_MP_TAC FQ_NE_VIA_DIV THEN MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_mul k (ring_sub k s (ring_1 k))
        (ring_sub k (ring_add k (ring_pow k s 2) (ring_1 k))
                    (ring_pow k t 2)):A`;
      `ring_mul k (ring_pow k t 2) (ring_sub k t (ring_1 k)):A`] THEN
    side_tac]);;

(* ------------------------------------------------------------------------- *)
(* In a field in which 2 is nonzero, 4 and 8 are nonzero.                    *)
(* ------------------------------------------------------------------------- *)

let FQ_TWO_POWERS_NONZERO = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k)
        ==> ~(ring_of_num k 4 = ring_0 k) /\ ~(ring_of_num k 8 = ring_0 k)`,
  ASM_SMT_TAC[RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The maps alpha32 and psi commute with homomorphisms of fields.            *)
(* ------------------------------------------------------------------------- *)

let FERMAT_ALPHA32_MAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s t.
        field k /\ ring_homomorphism(k,k') h /\
        s IN ring_carrier k /\ t IN ring_carrier k
        ==> ec_map h (fermat_alpha32 k (s,t)) = fermat_alpha32 k' (h s,h t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[fermat_alpha32; ec_map; option_INJ; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

let FERMAT_PSI_MAP = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s t.
        field k /\ ring_homomorphism(k,k') h /\
        s IN ring_carrier k /\ t IN ring_carrier k
        ==> ec_map h (fermat_psi k (s,t)) = fermat_psi k' (h s,h t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[fermat_psi; ec_map; option_INJ; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The curves E : y^2 = x^3 - x and A : y^2 = x^3 + 4 x over a field in      *)
(* which 2 is nonzero. A is the curve y^2 = x^3 - 2 a x^2 + (a^2 - 4 b) x    *)
(* for E : y^2 = x^3 + a x^2 + b x with a = 0, b = -1, so the 2-isogeny      *)
(* of Elliptic/ecisog.ml is a homomorphism E -> A; its kernel is {O, (0,0)}. *)
(* ------------------------------------------------------------------------- *)

let FQ_ISOG2_COEFFS = prove
 (`!k:A ring.
        ring_neg k (ring_mul k (ring_of_num k 2) (ring_0 k)) = ring_0 k /\
        ring_sub k (ring_pow k (ring_0 k) 2)
                   (ring_mul k (ring_of_num k 4) (ring_neg k (ring_1 k))) =
        ring_of_num k 4`,
  GEN_TAC THEN CONJ_TAC THEN RING_TAC);;

let EC_X3_MINUS_X_ISOG2 = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k)
        ==> ec_nonsingular
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k) /\
            ec_nonsingular
             (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k) /\
            group_homomorphism
             (ec_group
               (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k),
              ec_group
               (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k))
             (ec_isog2 k (ring_0 k,ring_neg k (ring_1 k))) /\
            (!p. ec_curve
                  (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
                  p
                 ==> ec_curve
                      (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                      (ec_isog2 k (ring_0 k,ring_neg k (ring_1 k)) p) /\
                     (ec_isog2 k (ring_0 k,ring_neg k (ring_1 k)) p = NONE <=>
                      p = NONE \/ p = SOME(ring_0 k,ring_0 k)))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_neg k (ring_1 k):A`]
    EC_ISOG2_NONSINGULAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_neg k (ring_1 k):A`]
    EC_ISOG2_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FQ_ISOG2_COEFFS; RING_0; RING_1; RING_NEG; RING_NEG_EQ_0;
    FIELD_NONTRIVIAL; FQ_TWO_POWERS_NONZERO] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_neg k (ring_1 k):A`;
                 `p:(A#A)option`] EC_ISOG2_CURVE) THEN
  ASM_SIMP_TAC[FQ_ISOG2_COEFFS; RING_0; RING_1; RING_NEG; RING_NEG_EQ_0;
    FIELD_NONTRIVIAL; FQ_TWO_POWERS_NONZERO] THEN DISCH_TAC THEN
  POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2] THEN
  ASM_SMT_TAC[EC_CURVE_X0;
    RING_0; RING_1; RING_NEG]);;

(* The point (2,4) of A: its tangent has the slope 2, and the double of      *)
(* (2,4) is (0,0), a point of order 2. The point (1,0) of E has order 2 and  *)
(* is not in the kernel of the isogeny, which maps it to (0,0).              *)

let EC_X3_PLUS_4X_TORSION = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k)
        ==> ec_curve (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                     (SOME(ring_of_num k 2,ring_of_num k 4)) /\
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                   (SOME(ring_of_num k 2,ring_of_num k 4))
                   (SOME(ring_of_num k 2,ring_of_num k 4)) =
            SOME(ring_0 k,ring_0 k) /\
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                   (SOME(ring_0 k,ring_0 k)) (SOME(ring_0 k,ring_0 k)) =
            NONE /\
            ~(SOME(ring_of_num k 2,ring_of_num k 4) =
              SOME(ring_0 k,ring_0 k)) /\
            ec_curve
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
             (SOME(ring_1 k,ring_0 k)) /\
            ec_add
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
             (SOME(ring_1 k,ring_0 k)) (SOME(ring_1 k,ring_0 k)) = NONE /\
            ec_isog2 k (ring_0 k,ring_neg k (ring_1 k))
                     (SOME(ring_1 k,ring_0 k)) =
            SOME(ring_0 k,ring_0 k)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FQ_TWO_POWERS_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
             (SOME(ring_of_num k 2:A,ring_of_num k 4))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_curve; RING_OF_NUM] THEN RING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE; option_INJ; PAIR_EQ; ec_isog2; ec_curve;
    RING_0; RING_1] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
      `ring_of_num k 4:A`; `ring_0 k:A`;
      `ring_of_num k 2:A`; `ring_of_num k 4:A`;
      `ring_of_num k 2:A`; `ring_of_num k 4:A`; `ring_of_num k 2:A`]
     EC_ADD_BY_SLOPE) THEN
    ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `~(ring_of_num k 8:A = ring_0 k)` THEN
        REWRITE_TAC[CONTRAPOS_THM] THEN RING_TAC;
        RING_TAC];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
      CONJ_TAC THEN RING_TAC];
    RING_TAC;
    RING_TAC;
    RING_TAC;
    INV_RING_TAC;
    INV_RING_TAC]);;

(* The chord through (x,y) and (1,0) has the slope y / (x - 1).              *)

let EC_X3_MINUS_X_TRANSLATE = prove
 (`!(k:A ring) x y.
        field k /\
        ec_curve
         (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
         (SOME(x,y)) /\
        ~(x = ring_1 k)
        ==> ec_add
             (k,ring_0 k,ring_0 k,ring_0 k,ring_neg k (ring_1 k),ring_0 k)
             (SOME(x,y)) (SOME(ring_1 k,ring_0 k)) =
            SOME(ring_div k (ring_add k x (ring_1 k))
                            (ring_sub k x (ring_1 k)),
                 ring_neg k
                  (ring_div k (ring_mul k (ring_of_num k 2) y)
                              (ring_pow k (ring_sub k x (ring_1 k)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  SUBGOAL_THEN `~(ring_sub k x (ring_1 k):A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `ring_neg k (ring_1 k):A`; `ring_0 k:A`;
    `x:A`; `y:A`; `ring_1 k:A`; `ring_0 k:A`;
    `ring_div k y (ring_sub k x (ring_1 k)):A`]
   EC_ADD_BY_SLOPE) THEN
  ASM_REWRITE_TAC[RING_0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      REWRITE_TAC[ec_curve; RING_0; RING_1] THEN RING_TAC;
      RING_CARRIER_TAC;
      INV_RING_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN INV_RING_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_fermat_quartic_iface;;
type_invention_error := ellport_fermat_quartic_tie;;
