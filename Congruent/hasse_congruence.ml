(* ========================================================================= *)
(* The congruence of Kronecker and Hasse for the theta coordinates at the    *)
(* Heegner points of level 64.                                               *)
(*                                                                           *)
(* Let N be squarefree with N = 7 (mod 8), let n be odd, and let             *)
(* O_n = conductor_order (imq_field N) n be the order of conductor n of      *)
(* K = Q(sqrt(-N)). A point z with heegner_tau N n k c z is a point of level *)
(* 2^k for the order O_n and the class c of its Picard group                 *)
(* (Congruent/heegnertau.ml). Let s = fermat_s and t = fermat_t be the theta *)
(* coordinates of Modular/fermat_theta.ml, functions on Gamma_0(64) with     *)
(* s^4 + t^4 = 1.                                                            *)
(*                                                                           *)
(* Integrality. At a point z of level 2^k, k >= 3, the number j(8 z) is an   *)
(* algebraic integer (HEEGNER_TAU_KLEIN_J_INTEGRAL), hence                   *)
(*                                                                           *)
(*   HEEGNER_TAU_FERMAT_INTEGRAL: 2 s, 2 / s, 2 t and 2 / t are algebraic    *)
(*     integers at the points of level 2^k, k >= 3.                          *)
(*   HEEGNER_TAU_FERMAT_INTEGRAL_1: the same for the maximal order (n = 1,   *)
(*     with the class group of the ring of integers of K); there s and t are *)
(*     algebraic numbers.                                                    *)
(*                                                                           *)
(* The congruence. Let p be a prime not dividing 2 n N, P an ideal of O_n of *)
(* norm p, c a class, z a point of level 64 of c and w a point of level 64   *)
(* of the class c [P]^-1. Then                                               *)
(*                                                                           *)
(*      s(w) = s(z)^p   and   t(w) = t(z)^p   modulo the primes above P.     *)
(*                                                                           *)
(*   HEEGNER_HASSE_CONGRUENCE_PLACE: for every place of the field of         *)
(*     algebraic numbers above P, that is, every valuation ring v of         *)
(*     algebraic_numbers whose maximal ideal m contains P: the four values   *)
(*     are in v, and s(w) - s(z)^p and t(w) - t(z)^p are in m.               *)
(*   HEEGNER_HASSE_CONGRUENCE: for every subfield of the algebraic numbers   *)
(*     (subfield_generated algebraic_numbers l, for a set l) that contains   *)
(*     the four values, and every prime ideal Q of its ring of integers that *)
(*     contains P: the algebraic integers 2^p (s(w) - s(z)^p) and            *)
(*     2^p (t(w) - t(z)^p) are in Q.                                         *)
(*   HEEGNER_HASSE_CONGRUENCE_1: the same for the maximal order: for a prime *)
(*     ideal P of the integers of K whose norm is a prime not dividing 2 N,  *)
(*     and a finite Galois extension l of K inside the algebraic numbers.    *)
(*                                                                           *)
(* Proof. The conjugate B = cnj(P) is an ideal of norm p, and [B] = [P]^-1   *)
(* (IMQ_ORDER_PICARD_INV). Let a be an ideal of the class c. One of the      *)
(* p + 1 neighbours z' = p z, (z + i) / p (i < p) of z is a point of level   *)
(* 64 of the class c [B], and the quotient of discriminants at this          *)
(* neighbour, which is Delta(z) / Delta(p z) for z' = p z and                *)
(* p^12 Delta(z) / Delta((z + i) / p) for z' = (z + i) / p, is the number    *)
(* Delta(a) / Delta(a B) (HEEGNER_TAU_PRIME), a unit at every place above    *)
(* cnj(B) = P (IMQ_ORDER_DISCRIMINANT_QUOTIENT_UNIT). At such a place (v,m), *)
(* which lies above the odd prime p, the numbers j(z), s, 1 / s, t, 1 / t at *)
(* z and s, t at all the neighbours of z are in v, because j(z) and the      *)
(* doubles of the others are algebraic integers                              *)
(* (HEEGNER_TAU_NEIGHBOUR_FERMAT_INTEGRAL). So the congruence of Kronecker   *)
(* at the point z (FERMAT_HASSE_CONGRUENCE) gives s(z') - s(z)^p and         *)
(* t(z') - t(z)^p in m. The points w and z' are points of level 64 of one    *)
(* class, so w = g z' for some g in Gamma_0(64) (HEEGNER_TAU_UNIQUE), and    *)
(* s(w) = s(z'), t(w) = t(z') (FERMAT_THETA_INVARIANT).                      *)
(*                                                                           *)
(* For a prime Q of the integers of a subfield l there is a place (v,m) of   *)
(* the algebraic numbers with m INTER O_l = Q (ALGEBRAIC_PLACE_ABOVE), and   *)
(* 2^p (s(w) - s(z)^p) = 2^(p - 1) (2 s(w)) - (2 s(z))^p is an algebraic     *)
(* integer of l that lies in m.                                              *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I        *)
(* (1927), Satz 10 and Satz 11 (the congruence for the invariant j, proved   *)
(* with the quotients of discriminants); S. Lang, Elliptic Functions (the    *)
(* function Delta(alpha tau) / Delta(tau) and the congruence relation);      *)
(* D. A. Cox, Primes of the Form x^2 + n y^2, section 11.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 17 theorems of this file are kept.  *)

needs "Congruent/kronecker_congruence.ml";;
needs "Congruent/cm_units.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Every element of the Picard group of an integral domain is the class of   *)
(* one of its members, an invertible ideal.                                  *)
(* ------------------------------------------------------------------------- *)

let HHC_PICARD_CLASS_MEMBER = prove
 (`!(r:A ring) c.
      integral_domain r /\ c IN group_carrier(picard_group r)
      ==> ?j. invertible_ideal r j /\ j IN c`,
  ASM_SMT_TAC[PICARD_CLASS_EXISTS; IDEAL_CLASS_REFL;
    INVERTIBLE_IDEAL_IMP_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of 2 s, 2 / s, 2 t, 2 / t at the points of level 2^k, k >= 3. *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_FERMAT_INTEGRAL = prove
 (`!N n k c z.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ 3 <= k
      ==> algebraic_integer(Cx(&2) * fermat_s z) /\
          algebraic_integer(Cx(&2) * inv(fermat_s z)) /\
          algebraic_integer(Cx(&2) * fermat_t z) /\
          algebraic_integer(Cx(&2) * inv(fermat_t z))`,
  ASM_SMT_TAC[FERMAT_THETA_ALGEBRAIC_INTEGER; HEEGNER_TAU_IN_UPPER_HALFPLANE;
    HEEGNER_TAU_KLEIN_J_INTEGRAL]);;

(* A complex number with a nonzero integer multiple that is an algebraic     *)
(* integer is an algebraic number.                                           *)

let HHC_MULTIPLE_ALGEBRAIC_NUMBER = prove
 (`!k x. ~(k = 0) /\ algebraic_integer(Cx(&k) * x)
         ==> x IN ring_carrier algebraic_numbers`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP ALGEBRAIC_INTEGER_IN_ALGEBRAIC_NUMBERS)) THEN
  SUBGOAL_THEN `x = (Cx(&k) * x) / Cx(&k)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(k = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]]);;

let HEEGNER_TAU_FERMAT_INTEGRAL_1 = prove
 (`!N k c z.
      squarefree N /\ (N == 7) (mod 8) /\
      c IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
      heegner_tau N 1 k c z /\ 3 <= k
      ==> algebraic_integer(Cx(&2) * fermat_s z) /\
          algebraic_integer(Cx(&2) * inv(fermat_s z)) /\
          algebraic_integer(Cx(&2) * fermat_t z) /\
          algebraic_integer(Cx(&2) * inv(fermat_t z)) /\
          fermat_s z IN ring_carrier algebraic_numbers /\
          fermat_t z IN ring_carrier algebraic_numbers`,
  ASM_SMT_TAC[HEEGNER_TAU_FERMAT_INTEGRAL; IMQ_ORDER_MAXIMAL;
    HHC_MULTIPLE_ALGEBRAIC_NUMBER; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Places of the field of algebraic numbers above a prime p: a number with   *)
(* a multiple by an integer prime to p that is an algebraic integer lies in  *)
(* the valuation ring. At a place above an odd prime p this gives j(z), s,   *)
(* 1 / s, t, 1 / t at a point z of level 2^k, k >= 3, and s, t at the        *)
(* neighbours p z and (z + i) / p of z.                                      *)
(* ------------------------------------------------------------------------- *)

let HHC_PLACE_MULTIPLE = prove
 (`!v m p k x.
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      prime p /\ Cx(&p) IN m /\ ~(p divides k) /\
      algebraic_integer(Cx(&k) * x)
      ==> x IN v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x = inv(Cx(&k)) * (Cx(&k) * x)` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&k) = Cx(&0))` MP_TAC THENL
     [ASM_SMT_TAC[DIVIDES_0; ALGEBRAIC_PLACE_PRIME];
      CONV_TAC COMPLEX_FIELD];
    ASM_SIMP_TAC[ALGEBRAIC_PLACE_PRIME; ALGEBRAIC_PLACE]]);;

let HHC_MEMBERS = prove
 (`!N n k c z p v m.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ 3 <= k /\
      prime p /\ ~(p = 2) /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      Cx(&p) IN m
      ==> klein_j z IN v /\
          fermat_s z IN v /\ inv(fermat_s z) IN v /\
          fermat_t z IN v /\ inv(fermat_t z) IN v /\
          fermat_s(Cx(&p) * z) IN v /\ fermat_t(Cx(&p) * z) IN v /\
          (!i. fermat_s((z + Cx(&i)) / Cx(&p)) IN v /\
               fermat_t((z + Cx(&i)) / Cx(&p)) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    MP_TAC(SPECL
     [`N:num`; `n:num`; `k:num`; `c:(complex->bool)->bool`; `z:complex`;
      `0`] HEEGNER_TAU_KLEIN_J_INTEGRAL) THEN
    ASM_REWRITE_TAC[LE_0; real_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[HHC_PLACE_MULTIPLE; DIVIDES_PRIME_PRIME; PRIME_2;
    HEEGNER_TAU_FERMAT_INTEGRAL; HEEGNER_TAU_NEIGHBOUR_FERMAT_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* The theta coordinates at the points of level 64 depend only on the class. *)
(* ------------------------------------------------------------------------- *)

let HHC_FERMAT_CLASS_64 = prove
 (`!N n c z w.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n 6 c z /\ heegner_tau N n 6 c w
      ==> fermat_s w = fermat_s z /\ fermat_t w = fermat_t z`,
  ASM_SMT_TAC[HEEGNER_TAU_UNIQUE; FERMAT_THETA_INVARIANT;
    HEEGNER_TAU_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of an ideal P of O_n of prime norm p, for p not dividing    *)
(* 2 n N: an ideal of norm p, with conjugate P, whose class is the inverse   *)
(* of the class of P; and c [P]^-1 is a class for every class c.             *)
(* ------------------------------------------------------------------------- *)

let HHC_CONJUGATE_IDEAL = prove
 (`!N n p P c.
      squarefree N /\ ODD n /\ prime p /\ coprime(p,2 * n * N) /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n))
      ==> ring_ideal (conductor_order (imq_field N) n) (IMAGE cnj P) /\
          ~(IMAGE cnj P = {Cx(&0)}) /\
          ideal_norm (conductor_order (imq_field N) n) (IMAGE cnj P) = p /\
          IMAGE cnj (IMAGE cnj P) = P /\
          group_inv (picard_group(conductor_order (imq_field N) n))
            (ideal_class (conductor_order (imq_field N) n) P) =
          ideal_class (conductor_order (imq_field N) n) (IMAGE cnj P) /\
          group_mul (picard_group(conductor_order (imq_field N) n)) c
            (group_inv (picard_group(conductor_order (imq_field N) n))
              (ideal_class (conductor_order (imq_field N) n) P)) IN
          group_carrier(picard_group(conductor_order (imq_field N) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p:num,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p,2 * n * N)` THEN SIMP_TAC[COPRIME_RMUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `p:num`;
    `ring_carrier(conductor_order (imq_field N) n)`; `P:complex->bool`]
   IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_CARRIER; IMQ_ORDER_CLAUSES] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[IMQ_ORDER_PICARD_INV] THEN
  SUBGOAL_THEN `~(IMAGE cnj P = {Cx(&0)})` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!a b:complex. a IN s /\ ~(a = b) ==> ~(s = {b})`) THEN
    ASM_SMT_TAC[CX_INJ; IN_IMAGE; CNJ_CX;
      IMQ_ORDER_IDEAL_NORM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; CNJ_CNJ; IMAGE_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[IMQ_ORDER_PRIME_SUBLATTICE; GROUP_MUL;
    IDEAL_CLASS_IN_PICARD_GROUP; IMQ_ORDER_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The congruence at the places. First for an ideal B of norm p, a point w   *)
(* of the class c [B] and a place above the conjugate of B: one of the       *)
(* neighbours of z is a point of the class c [B] at which the quotient of    *)
(* discriminants is the unit Delta(a) / Delta(a B), a an ideal of c.         *)
(* ------------------------------------------------------------------------- *)

let HHC_CONGRUENCE_CNJ = prove
 (`!N n p B c z w v m.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      prime p /\ coprime(p,2 * n * N) /\
      ring_ideal (conductor_order (imq_field N) n) B /\ ~(B = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) B = p /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n 6 c z /\
      heegner_tau N n 6
        (group_mul (picard_group(conductor_order (imq_field N) n)) c
          (ideal_class (conductor_order (imq_field N) n) B)) w /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      IMAGE cnj B SUBSET m
      ==> fermat_s z IN v /\ fermat_s w IN v /\
          fermat_t z IN v /\ fermat_t w IN v /\
          fermat_s w - fermat_s z pow p IN m /\
          fermat_t w - fermat_t z pow p IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,n) /\ coprime(p,2 * n) /\ ~(p = 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_RMUL; COPRIME_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(conductor_order (imq_field N) n)`
  ASSUME_TAC THENL [REWRITE_TAC[IMQ_ORDER_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[HEEGNER_TAU_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `B:complex->bool`]
    IMQ_ORDER_IDEAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&p) IN m` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE cnj B SUBSET m` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&p)`) THEN ASM_REWRITE_TAC[CNJ_CX];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `p:num`;
    `ring_carrier(conductor_order (imq_field N) n)`; `B:complex->bool`]
   IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_CARRIER] THEN STRIP_TAC THEN
  ABBREV_TAC
   `d = group_mul (picard_group(conductor_order (imq_field N) n)) c
          (ideal_class (conductor_order (imq_field N) n) B)` THEN
  SUBGOAL_THEN
   `d IN group_carrier(picard_group(conductor_order (imq_field N) n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; IDEAL_CLASS_IN_PICARD_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`conductor_order (imq_field N) n`; `c:(complex->bool)->bool`]
   HHC_PICARD_CLASS_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `p:num`; `a:complex->bool`; `B:complex->bool`;
    `v:complex->bool`; `m:complex->bool`]
   IMQ_ORDER_DISCRIMINANT_QUOTIENT_UNIT) THEN
  ASM_SIMP_TAC[HTAU_MOD4] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `6`; `c:(complex->bool)->bool`; `z:complex`;
    `p:num`; `v:complex->bool`; `m:complex->bool`] HHC_MEMBERS) THEN
  ASM_SMT_TAC[FERMAT_HASSE_CONGRUENCE; HEEGNER_TAU_PRIME;
    HHC_FERMAT_CLASS_64]);;

let HEEGNER_HASSE_CONGRUENCE_PLACE = prove
 (`!N n p P c z w v m.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      prime p /\ coprime(p,2 * n * N) /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n 6 c z /\
      heegner_tau N n 6
        (group_mul (picard_group(conductor_order (imq_field N) n)) c
          (group_inv (picard_group(conductor_order (imq_field N) n))
            (ideal_class (conductor_order (imq_field N) n) P))) w /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      P SUBSET m
      ==> fermat_s z IN v /\ fermat_s w IN v /\
          fermat_t z IN v /\ fermat_t w IN v /\
          fermat_s w - fermat_s z pow p IN m /\
          fermat_t w - fermat_t z pow p IN m`,
  ASM_SMT_TAC[HHC_CONJUGATE_IDEAL; HHC_CONGRUENCE_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* From a place to a prime of a subfield of the algebraic numbers, the field *)
(* generated by a set l. Its carrier is closed under the operations of the   *)
(* complex numbers; and if k x and k y are algebraic integers for a natural  *)
(* number k, then k^p (x - y^p) = k^(p - 1) (k x) - (k y)^p is an algebraic  *)
(* integer for p >= 1, which lies in the prime Q = m INTER O_l of the ring   *)
(* of integers O_l of that field if x - y^p is in m.                         *)
(* ------------------------------------------------------------------------- *)

let HHC_SUBFIELD_CLOSED = prove
 (`!l. (!n. Cx(&n) IN ring_carrier(subfield_generated algebraic_numbers l)) /\
       (!x n. x IN ring_carrier(subfield_generated algebraic_numbers l)
              ==> x pow n IN
                  ring_carrier(subfield_generated algebraic_numbers l)) /\
       (!x y. x IN ring_carrier(subfield_generated algebraic_numbers l) /\
              y IN ring_carrier(subfield_generated algebraic_numbers l)
              ==> x - y IN
                  ring_carrier(subfield_generated algebraic_numbers l)) /\
       (!x y. x IN ring_carrier(subfield_generated algebraic_numbers l) /\
              y IN ring_carrier(subfield_generated algebraic_numbers l)
              ==> x * y IN
                  ring_carrier(subfield_generated algebraic_numbers l))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `subfield_generated algebraic_numbers l` RING_OF_NUM) THEN
  MP_TAC(ISPEC `subfield_generated algebraic_numbers l` RING_POW) THEN
  MP_TAC(ISPEC `subfield_generated algebraic_numbers l` RING_SUB) THEN
  MP_TAC(ISPEC `subfield_generated algebraic_numbers l` RING_MUL) THEN
  SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
    RING_POW_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
    CONJUNCT2 ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH]);;

let HHC_PRIME_ABOVE = prove
 (`!l Q v m k x y p.
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      m INTER
      ring_carrier(ring_of_integers(subfield_generated algebraic_numbers l)) =
      Q /\
      x IN ring_carrier(subfield_generated algebraic_numbers l) /\
      y IN ring_carrier(subfield_generated algebraic_numbers l) /\
      algebraic_integer(Cx(&k) * x) /\ algebraic_integer(Cx(&k) * y) /\
      ~(p = 0) /\ x - y pow p IN m
      ==> Cx(&k pow p) * (x - y pow p) IN Q`,
  REPEAT STRIP_TAC THEN EXPAND_TAC "Q" THEN
  REWRITE_TAC[IN_INTER; ALGEBRAIC_INTEGER_SUBFIELD] THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_POW; ALGEBRAIC_INTEGER_NUM];
    ASM_SIMP_TAC[REAL_OF_NUM_POW; HHC_SUBFIELD_CLOSED];
    SUBGOAL_THEN
     `Cx(&k pow p) * (x - y pow p) =
      Cx(&k) pow (p - 1) * (Cx(&k) * x) - (Cx(&k) * y) pow p`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(p = 0)` THEN SPEC_TAC(`p:num`,`p:num`) THEN
      INDUCT_TAC THEN
      REWRITE_TAC[NOT_SUC; SUC_SUB1; CX_POW; COMPLEX_POW_MUL;
                  complex_pow] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[ALGEBRAIC_INTEGER_CLOSED]]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence modulo the primes above P of a subfield of the algebraic   *)
(* numbers that contains the values: level 64, for an order and for the      *)
(* maximal order.                                                            *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_HASSE_CONGRUENCE = prove
 (`!N n p P c z w l Q.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      prime p /\ coprime(p,2 * n * N) /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n 6 c z /\
      heegner_tau N n 6
        (group_mul (picard_group(conductor_order (imq_field N) n)) c
          (group_inv (picard_group(conductor_order (imq_field N) n))
            (ideal_class (conductor_order (imq_field N) n) P))) w /\
      prime_ideal (ring_of_integers(subfield_generated algebraic_numbers l))
                  Q /\
      P SUBSET Q /\
      fermat_s z IN ring_carrier(subfield_generated algebraic_numbers l) /\
      fermat_s w IN ring_carrier(subfield_generated algebraic_numbers l) /\
      fermat_t z IN ring_carrier(subfield_generated algebraic_numbers l) /\
      fermat_t w IN ring_carrier(subfield_generated algebraic_numbers l)
      ==> Cx(&2 pow p) * (fermat_s w - fermat_s z pow p) IN Q /\
          Cx(&2 pow p) * (fermat_t w - fermat_t z pow p) IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE_ABOVE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_HASSE_CONGRUENCE_PLACE) THEN
  ASM_SMT_TAC[HHC_CONJUGATE_IDEAL; HEEGNER_TAU_FERMAT_INTEGRAL; PRIME_0;
    HHC_PRIME_ABOVE]);;

let HEEGNER_HASSE_CONGRUENCE_1 = prove
 (`!N P a z w l Q.
      squarefree N /\ (N == 7) (mod 8) /\
      prime_ideal (ring_of_integers(imq_field N)) P /\ ~(P = {Cx(&0)}) /\
      prime(ideal_norm (ring_of_integers(imq_field N)) P) /\
      ~(ideal_norm (ring_of_integers(imq_field N)) P divides 2 * N) /\
      a IN group_carrier(class_group(ring_of_integers(imq_field N))) /\
      heegner_tau N 1 6 a z /\
      heegner_tau N 1 6
        (group_mul (class_group(ring_of_integers(imq_field N))) a
          (group_inv (class_group(ring_of_integers(imq_field N)))
            (ideal_class (ring_of_integers(imq_field N)) P))) w /\
      l IN finite_galois_subfields(imq_field N,algebraic_numbers) I /\
      prime_ideal (ring_of_integers(subfield_generated algebraic_numbers l))
                  Q /\
      P SUBSET Q /\
      fermat_s z IN l /\ fermat_s w IN l /\
      fermat_t z IN l /\ fermat_t w IN l
      ==> Cx(&2 pow (ideal_norm (ring_of_integers(imq_field N)) P)) *
          (fermat_s w -
           fermat_s z pow (ideal_norm (ring_of_integers(imq_field N)) P))
          IN Q /\
          Cx(&2 pow (ideal_norm (ring_of_integers(imq_field N)) P)) *
          (fermat_t w -
           fermat_t z pow (ideal_norm (ring_of_integers(imq_field N)) P))
          IN Q`,
  ASM_SMT_TAC[HEEGNER_HASSE_CONGRUENCE; IMQ_ORDER_MAXIMAL;
    PRIME_IMP_RING_IDEAL; PRIME_COPRIME_EQ; IN_FINITE_GALOIS_SUBFIELDS;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;
