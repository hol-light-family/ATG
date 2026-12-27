(* ========================================================================= *)
(* The 2-isogeny on the Fermat quartic. For a field k of characteristic not  *)
(* 2 and a point (s,t) of the quartic s^4 + t^4 = 1 with s t nonzero,        *)
(*                                                                           *)
(*      phihat(psi(s,t)) = alpha32(s,t) + beta32(s,t)                        *)
(*                                                                           *)
(* in the group of A : y^2 = x^3 + 4 x. Here psi(s,t) = fermat_psi k (s,t)   *)
(* is a point of E : y^2 = x^3 - x, alpha32 and beta32 are the points        *)
(* fermat_alpha32 k (s,t) and fermat_beta32 k (s,t) of A, and phihat is the  *)
(* 2-isogeny E -> A with kernel {O, (0,0)}, that is ec_isog2 k (0,-1)        *)
(* (FERMAT_PSI_ISOGENY). Over the complex numbers, in the theta coordinates  *)
(* of the modular curve X_0(64), this is the relation                        *)
(*                                                                           *)
(*      phihat o psi = f o alpha + f o beta                                  *)
(*                                                                           *)
(* where f : X_0(32) -> A is the modular parametrization of A and alpha,     *)
(* beta : X_0(64) -> X_0(32) are the two degeneracy maps.                    *)
(*                                                                           *)
(* The special fibre: the sum is O exactly on s = 1 + t, where psi lies in   *)
(* the kernel of phihat (FISOG_KERNEL, FISOG_GENERIC). It forces             *)
(* t^2 + t + 2 = 0 (FISOG_SPECIAL).                                          *)
(*                                                                           *)
(* The proof is the group law with a given line (Silverman and Tate,         *)
(* Rational Points on Elliptic Curves, I.4 for the group law and III.4 for   *)
(* the 2-isogeny). Write psi = (x,y), alpha32 = (x1,y1), beta32 = (x2,y2).   *)
(* Where x is nonzero put w = y / x and                                      *)
(*                                                                           *)
(*      l = (2 + (1 + t) w) / s,        n = -(2 s w / (1 - t)).              *)
(*                                                                           *)
(* The line y = l x + n passes through alpha32 and beta32, and the cubic     *)
(* x^3 + 4 x - (l x + n)^2 has the roots x1, x2 and w^2 (the product         *)
(* x1 x2 w^2 = n^2 holds identically), so that the third point of the line   *)
(* on A is -phihat(psi) = (w^2, -(y (x^2 + 1) / x^2)). As l and n have the   *)
(* denominators s, 1 - t and x only, this covers the chord and the tangent   *)
(* at once. Each of these identities is, after multiplication with its       *)
(* denominator, a polynomial in s and t divisible by s^4 + t^4 - 1.          *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecisog.ml";;

needs "Elliptic/fermat_quartic.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real.                                                               *)
let ellport_fermat_isogeny_iface = !the_interface;;
let ellport_fermat_isogeny_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cancellation of a nonzero factor c in a goal a = b over the field k: the  *)
(* goal c a = c b is left.                                                   *)
(* ------------------------------------------------------------------------- *)

let FISOG_CANCEL_TAC c =
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; c] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    RING_CARRIER_TAC; NONZERO_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The identities modulo s^4 + t^4 = 1. Here nx and ny are the numerators    *)
(* of psi = (nx / (t^2 (t - 1)), -(ny / (t^3 (t - 1)))). With m = 2 t nx -   *)
(* (1 + t) ny the four equations are                                         *)
(*                                                                           *)
(*   4 s^3 (t nx) = 2 (1 + t) (1 - t) m + 2 s^2 (1 - t) ny                   *)
(*   (2 s^2 + 2 (1 + t)^2) s^2 (t nx)^2 + s^2 (1 - t^2) ny^2 = (1 - t^2) m^2 *)
(*   4 s^2 (1 + t) (t nx)^2 + (2 s^2 + 2 (1 + t)^2) (1 - t) ny^2             *)
(*     = 4 (1 - t)^2 (1 + t) (t nx)^2 - 4 (1 - t^2) m ny                     *)
(*   s nx (nx^2 + t^4 (t - 1)^2) + (1 - t) m ny = -(2 s^2 (t nx)^2)          *)
(*                                                                           *)
(* In this order they say, with the denominators cleared, that beta32 lies   *)
(* on the line, that x1 + x2 + w^2 = l^2, that x1 x2 + x1 w^2 + x2 w^2 =     *)
(* 4 - 2 l n, and that -phihat(psi) lies on the line. In each the difference *)
(* of the two sides is a multiple of s^4 + t^4 - 1 in Z[s,t].                *)
(* ------------------------------------------------------------------------- *)

let FISOG_POLY = prove
 (`!(k:A ring) s t nx ny.
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ring_add k (ring_pow k s 4) (ring_pow k t 4) = ring_1 k /\
        nx =
        ring_sub k
         (ring_add k
           (ring_sub k (ring_sub k (ring_pow k s 3) (ring_pow k s 2))
                       (ring_mul k (ring_sub k (ring_pow k t 2) (ring_1 k)) s))
           (ring_pow k t 3))
         (ring_1 k) /\
        ny =
        ring_add k
         (ring_sub k
           (ring_mul k (ring_add k t (ring_of_num k 2))
                       (ring_sub k (ring_pow k s 3) (ring_pow k s 2)))
           (ring_mul k
             (ring_sub k (ring_sub k (ring_pow k t 3) t) (ring_of_num k 2))
             s))
         (ring_mul k
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_pow k t 3))
             (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k t 2))
               (ring_add k (ring_mul k (ring_of_num k 3) t)
                           (ring_of_num k 2))))
           (ring_sub k t (ring_1 k)))
        ==> ring_mul k (ring_of_num k 4)
             (ring_mul k (ring_pow k s 3) (ring_mul k t nx)) =
            ring_add k
             (ring_mul k (ring_of_num k 2)
               (ring_mul k
                 (ring_mul k (ring_add k (ring_1 k) t)
                             (ring_sub k (ring_1 k) t))
                 (ring_sub k (ring_mul k (ring_of_num k 2) (ring_mul k t nx))
                             (ring_mul k (ring_add k (ring_1 k) t) ny))))
             (ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_pow k s 2)
                           (ring_mul k (ring_sub k (ring_1 k) t) ny))) /\
            ring_add k
             (ring_mul k
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                 (ring_mul k (ring_of_num k 2)
                             (ring_pow k (ring_add k (ring_1 k) t) 2)))
               (ring_mul k (ring_pow k s 2)
                           (ring_pow k (ring_mul k t nx) 2)))
             (ring_mul k (ring_pow k s 2)
               (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
                           (ring_pow k ny 2))) =
            ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
             (ring_pow k
               (ring_sub k (ring_mul k (ring_of_num k 2) (ring_mul k t nx))
                           (ring_mul k (ring_add k (ring_1 k) t) ny)) 2) /\
            ring_add k
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k s 2)
                 (ring_mul k (ring_add k (ring_1 k) t)
                             (ring_pow k (ring_mul k t nx) 2))))
             (ring_mul k
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                 (ring_mul k (ring_of_num k 2)
                             (ring_pow k (ring_add k (ring_1 k) t) 2)))
               (ring_mul k (ring_sub k (ring_1 k) t) (ring_pow k ny 2))) =
            ring_sub k
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k (ring_sub k (ring_1 k) t) 2)
                 (ring_mul k (ring_add k (ring_1 k) t)
                             (ring_pow k (ring_mul k t nx) 2))))
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
                 (ring_mul k
                   (ring_sub k
                     (ring_mul k (ring_of_num k 2) (ring_mul k t nx))
                     (ring_mul k (ring_add k (ring_1 k) t) ny))
                   ny))) /\
            ring_add k
             (ring_mul k s
               (ring_mul k nx
                 (ring_add k (ring_pow k nx 2)
                   (ring_mul k (ring_pow k t 4)
                               (ring_pow k (ring_sub k t (ring_1 k)) 2)))))
             (ring_mul k (ring_sub k (ring_1 k) t)
               (ring_mul k
                 (ring_sub k (ring_mul k (ring_of_num k 2) (ring_mul k t nx))
                             (ring_mul k (ring_add k (ring_1 k) t) ny))
                 ny)) =
            ring_neg k
             (ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_pow k s 2)
                           (ring_pow k (ring_mul k t nx) 2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same in the coordinates of psi. With psi = (x,y), x nonzero and       *)
(* w = y / x the numerators are nx = x t^2 (t - 1) and ny = -(w x t^3        *)
(* (t - 1)), and after cancellation of (x t^3 (t - 1))^2 the four identities *)
(* become relations between s, t, w and x: with m = 2 + (1 + t) w,           *)
(*                                                                           *)
(*   4 s^3 = 2 (1 + t) (1 - t) m - 2 s^2 (1 - t) w                           *)
(*   (2 s^2 + 2 (1 + t)^2) s^2 + s^2 (1 - t^2) w^2 = (1 - t^2) m^2           *)
(*   4 s^2 (1 + t) + (2 s^2 + 2 (1 + t)^2) (1 - t) w^2                       *)
(*     = 4 (1 - t)^2 (1 + t) + 4 (1 - t^2) m w                               *)
(*   s (1 - t) (x^2 + 1) + (1 - t) m (w x) = 2 s^2 x.                        *)
(*                                                                           *)
(* The first two lemmas recover a numerator from a quotient in a field.      *)
(* ------------------------------------------------------------------------- *)

let FISOG_DIV_CLEAR = prove
 (`!f a b x:A.
        ring_div f a b = x
        ==> field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
            ~(b = ring_0 f)
            ==> x IN ring_carrier f /\ ring_mul f x b = a`,
  ASM_SMT_TAC[RING_DIV; FIELD_DIV_RMUL]);;

let FISOG_NEG_DIV_CLEAR = prove
 (`!f a b y:A.
        ring_neg f (ring_div f a b) = y
        ==> field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
            ~(b = ring_0 f)
            ==> y IN ring_carrier f /\ ring_neg f (ring_mul f y b) = a`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; INV_RING_TAC]);;

let FISOG_RELATIONS = prove
 (`!(k:A ring) s t x y w.
        field k /\ fermat_point k (s,t) /\
        fermat_psi k (s,t) = SOME(x,y) /\ ~(x = ring_0 k) /\
        w = ring_div k y x
        ==> x IN ring_carrier k /\ y IN ring_carrier k /\
            w IN ring_carrier k /\ ring_mul k w x = y /\
            ring_mul k (ring_of_num k 4) (ring_pow k s 3) =
            ring_sub k
             (ring_mul k (ring_of_num k 2)
               (ring_mul k
                 (ring_mul k (ring_add k (ring_1 k) t)
                             (ring_sub k (ring_1 k) t))
                 (ring_add k (ring_of_num k 2)
                             (ring_mul k (ring_add k (ring_1 k) t) w))))
             (ring_mul k (ring_of_num k 2)
               (ring_mul k (ring_pow k s 2)
                           (ring_mul k (ring_sub k (ring_1 k) t) w))) /\
            ring_add k
             (ring_mul k
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                 (ring_mul k (ring_of_num k 2)
                             (ring_pow k (ring_add k (ring_1 k) t) 2)))
               (ring_pow k s 2))
             (ring_mul k (ring_pow k s 2)
               (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
                           (ring_pow k w 2))) =
            ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
             (ring_pow k
               (ring_add k (ring_of_num k 2)
                           (ring_mul k (ring_add k (ring_1 k) t) w)) 2) /\
            ring_add k
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k s 2) (ring_add k (ring_1 k) t)))
             (ring_mul k
               (ring_add k
                 (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                 (ring_mul k (ring_of_num k 2)
                             (ring_pow k (ring_add k (ring_1 k) t) 2)))
               (ring_mul k (ring_sub k (ring_1 k) t) (ring_pow k w 2))) =
            ring_add k
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k (ring_sub k (ring_1 k) t) 2)
                           (ring_add k (ring_1 k) t)))
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
                 (ring_mul k
                   (ring_add k (ring_of_num k 2)
                               (ring_mul k (ring_add k (ring_1 k) t) w))
                   w))) /\
            ring_add k
             (ring_mul k s
               (ring_mul k (ring_sub k (ring_1 k) t)
                           (ring_add k (ring_pow k x 2) (ring_1 k))))
             (ring_mul k (ring_sub k (ring_1 k) t)
               (ring_mul k
                 (ring_add k (ring_of_num k 2)
                             (ring_mul k (ring_add k (ring_1 k) t) w))
                 (ring_mul k w x))) =
            ring_mul k (ring_of_num k 2) (ring_mul k (ring_pow k s 2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fermat_point]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [fermat_psi]) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP FISOG_DIV_CLEAR)
   (MP_TAC o MATCH_MP FISOG_NEG_DIV_CLEAR)) THEN
  REPLICATE_TAC 2 (ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; NONZERO_TAC];
    STRIP_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FISOG_DIV_CLEAR o SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:A`; `t:A`;
    `ring_mul k x (ring_mul k (ring_pow k t 2) (ring_sub k t (ring_1 k))):A`;
    `ring_neg k
      (ring_mul k (ring_mul k w x)
                  (ring_mul k (ring_pow k t 3) (ring_sub k t (ring_1 k)))):A`]
   FISOG_POLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  KEEP_EQS_TAC [] THEN
  MATCH_MP_TAC(TAUT
   `(a ==> a') /\ (b ==> b') /\ (c ==> c') /\ (d ==> d')
    ==> a /\ b /\ c /\ d ==> a' /\ b' /\ c' /\ d'`) THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN
  FISOG_CANCEL_TAC
   `ring_pow k
     (ring_mul k x (ring_mul k (ring_pow k t 3) (ring_sub k t (ring_1 k))))
     2:A` THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The line. For s, t, x, w in a field with these four relations and with    *)
(* y = w x, the line y = l x + n passes through (x1,y1) and (x2,y2), the     *)
(* sums x1 + x2 + x3 and x1 x2 + x1 x3 + x2 x3 are those of the roots of     *)
(* x^3 + 4 x - (l x + n)^2, and (x3,-y3) lies on the line, where (x3,y3) =   *)
(* (y^2 / x^2, y (x^2 + 1) / x^2): the hypotheses of EC_ADD_COLLINEAR. Each  *)
(* of the last four identities follows from one of the four relations.       *)
(* ------------------------------------------------------------------------- *)

let FISOG_LINE = prove
 (`!(k:A ring) s t x y w l n x1 y1 x2 y2 x3 y3.
        field k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        x IN ring_carrier k /\ w IN ring_carrier k /\
        ~(s = ring_0 k) /\ ~(x = ring_0 k) /\
        ~(ring_sub k (ring_1 k) t = ring_0 k) /\
        ~(ring_sub k (ring_1 k) (ring_pow k t 2) = ring_0 k) /\
        ring_mul k (ring_of_num k 4) (ring_pow k s 3) =
        ring_sub k
         (ring_mul k (ring_of_num k 2)
           (ring_mul k
             (ring_mul k (ring_add k (ring_1 k) t)
                         (ring_sub k (ring_1 k) t))
             (ring_add k (ring_of_num k 2)
                         (ring_mul k (ring_add k (ring_1 k) t) w))))
         (ring_mul k (ring_of_num k 2)
           (ring_mul k (ring_pow k s 2)
                       (ring_mul k (ring_sub k (ring_1 k) t) w))) /\
        ring_add k
         (ring_mul k
           (ring_add k
             (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
             (ring_mul k (ring_of_num k 2)
                         (ring_pow k (ring_add k (ring_1 k) t) 2)))
           (ring_pow k s 2))
         (ring_mul k (ring_pow k s 2)
           (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
                       (ring_pow k w 2))) =
        ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
         (ring_pow k
           (ring_add k (ring_of_num k 2)
                       (ring_mul k (ring_add k (ring_1 k) t) w)) 2) /\
        ring_add k
         (ring_mul k (ring_of_num k 4)
           (ring_mul k (ring_pow k s 2) (ring_add k (ring_1 k) t)))
         (ring_mul k
           (ring_add k
             (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
             (ring_mul k (ring_of_num k 2)
                         (ring_pow k (ring_add k (ring_1 k) t) 2)))
           (ring_mul k (ring_sub k (ring_1 k) t) (ring_pow k w 2))) =
        ring_add k
         (ring_mul k (ring_of_num k 4)
           (ring_mul k (ring_pow k (ring_sub k (ring_1 k) t) 2)
                       (ring_add k (ring_1 k) t)))
         (ring_mul k (ring_of_num k 4)
           (ring_mul k (ring_sub k (ring_1 k) (ring_pow k t 2))
             (ring_mul k
               (ring_add k (ring_of_num k 2)
                           (ring_mul k (ring_add k (ring_1 k) t) w))
               w))) /\
        ring_add k
         (ring_mul k s
           (ring_mul k (ring_sub k (ring_1 k) t)
                       (ring_add k (ring_pow k x 2) (ring_1 k))))
         (ring_mul k (ring_sub k (ring_1 k) t)
           (ring_mul k
             (ring_add k (ring_of_num k 2)
                         (ring_mul k (ring_add k (ring_1 k) t) w))
             (ring_mul k w x))) =
        ring_mul k (ring_of_num k 2) (ring_mul k (ring_pow k s 2) x) /\
        y = ring_mul k w x /\
        l = ring_div k
             (ring_add k (ring_of_num k 2)
                         (ring_mul k (ring_add k (ring_1 k) t) w)) s /\
        n = ring_neg k
             (ring_div k (ring_mul k (ring_of_num k 2) (ring_mul k s w))
                         (ring_sub k (ring_1 k) t)) /\
        x1 = ring_div k (ring_mul k (ring_of_num k 2) (ring_pow k s 2))
                        (ring_sub k (ring_1 k) (ring_pow k t 2)) /\
        y1 = ring_div k (ring_mul k (ring_of_num k 4) s)
                        (ring_sub k (ring_1 k) (ring_pow k t 2)) /\
        x2 = ring_div k
              (ring_mul k (ring_of_num k 2) (ring_add k (ring_1 k) t))
              (ring_sub k (ring_1 k) t) /\
        y2 = ring_div k (ring_mul k (ring_of_num k 4) (ring_pow k s 2))
                        (ring_pow k (ring_sub k (ring_1 k) t) 2) /\
        x3 = ring_div k (ring_pow k y 2) (ring_pow k x 2) /\
        y3 = ring_div k
              (ring_mul k y
                (ring_sub k (ring_pow k x 2) (ring_neg k (ring_1 k))))
              (ring_pow k x 2)
        ==> y1 = ring_add k (ring_mul k l x1) n /\
            y2 = ring_add k (ring_mul k l x2) n /\
            ring_add k (ring_add k x1 x2) x3 =
            ring_sub k (ring_pow k l 2) (ring_0 k) /\
            ring_add k (ring_add k (ring_mul k x1 x2) (ring_mul k x1 x3))
                       (ring_mul k x2 x3) =
            ring_sub k (ring_of_num k 4)
                       (ring_mul k (ring_of_num k 2) (ring_mul k l n)) /\
            y3 = ring_neg k (ring_add k (ring_mul k l x3) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  MATCH_MP_TAC(TAUT
   `l1 /\ (q2 ==> l2) /\ (q3 ==> l3) /\ (q4 ==> l4) /\ (q5 ==> l5)
    ==> q2 ==> q3 ==> q4 ==> q5 ==> l1 /\ l2 /\ l3 /\ l4 /\ l5`) THEN
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN INV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The generic fibre s /= 1 + t: there the first coordinate of psi is not    *)
(* zero, and the sum of alpha32 and beta32 is the point phihat(psi), in      *)
(* particular not O.                                                         *)
(* ------------------------------------------------------------------------- *)

let FISOG_GENERIC = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t) /\
        ~(s = ring_add k (ring_1 k) t)
        ==> ec_isog2 k (ring_0 k,ring_neg k (ring_1 k)) (fermat_psi k (s,t)) =
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                   (fermat_alpha32 k (s,t)) (fermat_beta32 k (s,t)) /\
            ~(ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                     (fermat_alpha32 k (s,t)) (fermat_beta32 k (s,t)) =
              NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL FERMAT_ALPHA32_CURVE) THEN
  MP_TAC(SPEC_ALL FERMAT_BETA32_CURVE) THEN
  ASM_SIMP_TAC[fermat_alpha32; fermat_beta32] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?x y:A. fermat_psi k (s,t) = SOME(x,y)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[fermat_psi] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL FERMAT_PSI_X_ZERO) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `w:A = ring_div k y x` THEN
  ABBREV_TAC
   `l:A = ring_div k
           (ring_add k (ring_of_num k 2)
                       (ring_mul k (ring_add k (ring_1 k) t) w)) s` THEN
  ABBREV_TAC
   `n:A = ring_neg k
           (ring_div k (ring_mul k (ring_of_num k 2) (ring_mul k s w))
                       (ring_sub k (ring_1 k) t))` THEN
  MP_TAC(SPEC_ALL FISOG_RELATIONS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fermat_point]) THEN
  ASM_SIMP_TAC[ec_isog2] THEN
  MATCH_MP_TAC(MESON[option_DISTINCT]
   `q = SOME(a:A#A) ==> SOME a = q /\ ~(q = NONE)`) THEN
  MATCH_MP_TAC EC_ADD_COLLINEAR THEN
  MAP_EVERY EXISTS_TAC [`l:A`; `n:A`] THEN
  ASM_SIMP_TAC[RING_0; RING_OF_NUM; EC_X3_MINUS_X_ISOG2] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [EXPAND_TAC "l" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[FISOG_LINE]);;

(* ------------------------------------------------------------------------- *)
(* The special fibres. On s^2 = (1 + t)^2 the equation of the quartic is     *)
(* 2 t (1 + t) (t^2 + t + 2) = 0, so t^2 + t + 2 = 0. On s = 1 + t the first *)
(* coordinate of psi is zero, so that phihat(psi) = O, and alpha32 and       *)
(* beta32 have the same first coordinate and second coordinates with the     *)
(* sum 4 (t^2 + t + 2) / (1 - t)^2 = 0: their sum is O.                      *)
(* ------------------------------------------------------------------------- *)

let FISOG_SPECIAL = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t) /\
        ring_pow k s 2 = ring_pow k (ring_add k (ring_1 k) t) 2
        ==> ring_add k (ring_pow k t 2) (ring_add k t (ring_of_num k 2)) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fermat_point]) THEN
  MATCH_MP_TAC FIELD_MUL_LCANCEL_0 THEN
  EXISTS_TAC
   `ring_mul k (ring_of_num k 2)
               (ring_mul k t (ring_add k (ring_1 k) t)):A` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; NONZERO_TAC;
    RING_TAC]);;

let FISOG_KERNEL = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t) /\
        s = ring_add k (ring_1 k) t
        ==> ec_isog2 k (ring_0 k,ring_neg k (ring_1 k)) (fermat_psi k (s,t)) =
            NONE /\
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                   (fermat_alpha32 k (s,t)) (fermat_beta32 k (s,t)) = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[fermat_psi; FERMAT_PSI_X_ZERO; ec_isog2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `ring_add k (ring_1 k) t:A`; `t:A`]
    FERMAT_POINT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `ring_add k (ring_1 k) t:A`; `t:A`]
    FISOG_SPECIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [fermat_point]) THEN
  REWRITE_TAC[fermat_alpha32; fermat_beta32; EC_ADD_EQ_NONE] THEN
  CONJ_TAC THEN INV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let FERMAT_PSI_ISOGENY = prove
 (`!(k:A ring) s t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ fermat_point k (s,t)
        ==> ec_isog2 k (ring_0 k,ring_neg k (ring_1 k)) (fermat_psi k (s,t)) =
            ec_add (k,ring_0 k,ring_0 k,ring_0 k,ring_of_num k 4,ring_0 k)
                   (fermat_alpha32 k (s,t)) (fermat_beta32 k (s,t))`,
  ASM_SMT_TAC[FISOG_KERNEL; FISOG_GENERIC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_fermat_isogeny_iface;;
type_invention_error := ellport_fermat_isogeny_tie;;
