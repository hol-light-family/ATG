(* ========================================================================= *)
(* Quotients of discriminants of ideals of the orders of imaginary quadratic *)
(* fields at the places of the algebraic numbers: integrality, and units     *)
(* above the conjugate of a prime ideal.                                     *)
(*                                                                           *)
(* Let N be squarefree, n > 0, O the order of conductor n of Q(sqrt(-N)),    *)
(* conductor_order (imq_field N) n, p a prime number that does not divide    *)
(* n, P an ideal of O of norm p, a an invertible ideal of O, and Delta the   *)
(* discriminant of a lattice (lattice_delta of                               *)
(* Modular/lattice_functions.ml). A place (v,m) of the algebraic numbers is  *)
(* a valuation subring v of the field algebraic_numbers with its maximal     *)
(* ideal m (ANT/algebraic_places.ml).                                        *)
(*                                                                           *)
(*   CMU_QUOTIENT_INTEGRAL: if p lies in m, then                             *)
(*     Delta(a) / Delta(a P) lies in v.                                      *)
(*   IMQ_ORDER_DISCRIMINANT_QUOTIENT_UNIT: if p does not divide 2 n N and    *)
(*     the conjugate cnj(P) of P is contained in m, then                     *)
(*     Delta(a) / Delta(a P) is a unit of v: it lies in v and not in m.      *)
(*                                                                           *)
(* The first is stated for every squarefree N and every n > 0; the second    *)
(* for N = 3 (mod 4) and odd n, the case of the Heegner points, and          *)
(* CMU_QUOTIENT_UNIT is the same statement for every squarefree N and every  *)
(* n > 0.                                                                    *)
(*                                                                           *)
(* Integrality. The ideal a is a lattice b (Z z + Z) with z in the upper     *)
(* half-plane, and a P is a sublattice of a with a cyclic quotient of order  *)
(* p (IMQ_ORDER_PRIME_SUBLATTICE), so it is one of the p + 1 lattices        *)
(* b (Z p z + Z) and b (Z (z + i) + Z p), i < p (LATTICE_SUBLATTICES_PRIME). *)
(* The quotient of the discriminants is Delta(z) / Delta(p z) or             *)
(* p^12 Delta(z) / Delta((z + i) / p) (LATTICE_DELTA_SUBLATTICE_TAU), and    *)
(* these numbers lie in every integrally closed ring that contains j(z) and  *)
(* the reciprocals of 1, ..., p - 1 (DISCRIMINANT_QUOTIENTS_INTEGRAL). Here  *)
(* j(z) is the invariant of a, an algebraic integer                          *)
(* (IMQ_ORDER_LATTICE_J_INTEGRAL), and v is such a ring                      *)
(* (ALGEBRAIC_PLACE_RING). The statement for a lattice L, a sublattice of    *)
(* L with a cyclic quotient of prime order p, and a place above p whose      *)
(* ring contains the invariant of L is CMU_LATTICE_QUOTIENT_INTEGRAL.        *)
(*                                                                           *)
(* Units. Some power P^e, e > 0, is a principal ideal (x)                    *)
(* (IMQ_ORDER_INVERTIBLE_POW_PRINCIPAL), and                                 *)
(*                                                                           *)
(*   Delta(a) / Delta(a P^e) = Delta(a) / Delta(x a) = x^12                  *)
(*                                                  (CMU_PRINCIPAL_QUOTIENT) *)
(*                                                                           *)
(* is the product of the numbers Delta(a P^i) / Delta(a P^(i+1)), i < e,     *)
(* which lie in v by the first theorem for the invertible ideals a P^i. So   *)
(* if the first factor Delta(a) / Delta(a P) lies in m, then x^12 lies in m  *)
(* (CMU_CHAIN), and x lies in m, since m is a prime ideal of v and x, an     *)
(* element of O, is an algebraic integer (CMU_PLACE_POW,                     *)
(* CMU_ORDER_ALGEBRAIC_INTEGER). But x does not lie in m                     *)
(* (CMU_GENERATOR_UNIT): P and cnj(P) are prime ideals of O                  *)
(* (IMQ_ORDER_PRIME_SUBLATTICE), hence maximal ideals, as the quotients of   *)
(* O by its nonzero ideals are finite (CMU_PRIME_IDEAL_MAXIMAL), so that m   *)
(* meets O in cnj(P) (CMU_PLACE_INTER_ORDER); then x in m gives P^e = (x)    *)
(* inside cnj(P), P inside cnj(P), and P = cnj(P), which is false for a      *)
(* prime p that does not divide 2 n N (IMQ_ORDER_PRIME_SPLIT).               *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I        *)
(* (1927), Satz 10; S. Lang, Elliptic Functions, chapter 12 (the function    *)
(* Delta(alpha tau) / Delta(tau) and the prime factorization of its          *)
(* values); D. A. Cox, Primes of the Form x^2 + n y^2, section 7 (orders in  *)
(* imaginary quadratic fields).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

needs "Modular/discriminant_quotients.ml";;
needs "ANT/algebraic_places.ml";;
needs "Congruent/singular_moduli.ml";;
needs "Congruent/imqpicard.ml";;
needs "Congruent/heegnerprimes.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Lattices. For a lattice L, a sublattice L2 with a cyclic quotient of      *)
(* prime order p, and a place (v,m) above p whose ring contains the          *)
(* invariant j(L): the quotient Delta(L) / Delta(L2) lies in v.              *)
(* ------------------------------------------------------------------------- *)

let CMU_LATTICE_QUOTIENT_INTEGRAL = prove
 (`!p L L2 v m.
        prime p /\ complex_lattice L /\ cyclic_sublattice p L2 L /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        Cx(&p) IN m /\ lattice_j L IN v
        ==> lattice_delta L / lattice_delta L2 IN v`,
  ASM_SMT_TAC[COMPLEX_LATTICE_TAU; LATTICE_J_TAU;
    DISCRIMINANT_QUOTIENTS_INTEGRAL; ALGEBRAIC_PLACE_RING;
    LATTICE_DELTA_SUBLATTICE_TAU; PRIME_0; LATTICE_SUBLATTICES_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The orders. Their elements are algebraic integers; a nonzero prime ideal  *)
(* is a maximal ideal, since the quotient is a finite integral domain; and   *)
(* the maximal ideal of a place that contains a maximal ideal P of the order *)
(* meets the order in P.                                                     *)
(* ------------------------------------------------------------------------- *)

let CMU_ORDER_ALGEBRAIC_INTEGER = prove
 (`!N n x. x IN ring_carrier (conductor_order (imq_field N) n)
           ==> algebraic_integer x`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`imq_field N`; `n:num`]
    CONDUCTOR_ORDER_SUBSET_RING_OF_INTEGERS) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th ->
    DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[imq_field; RING_OF_INTEGERS_SUBFIELD_GENERATED; IN_INTER] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM;
              INTEGRAL_ELEMENT_COMPLEX_RING] THEN
  SIMP_TAC[]);;

let CMU_PRIME_IDEAL_MAXIMAL = prove
 (`!N n P.
        squarefree N /\ ~(n = 0) /\
        prime_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)})
        ==> maximal_ideal (conductor_order (imq_field N) n) P`,
  ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; FIELD_QUOTIENT_RING;
    FINITE_INTEGRAL_DOMAIN_IMP_FIELD; INTEGRAL_DOMAIN_QUOTIENT_RING;
    IMQ_ORDER_IDEAL_NORM]);;

let CMU_PLACE_INTER_ORDER = prove
 (`!N n P v m.
        maximal_ideal (conductor_order (imq_field N) n) P /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        P SUBSET m
        ==> m INTER ring_carrier (conductor_order (imq_field N) n) = P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `maximal_ideal (conductor_order (imq_field N) n) P` THEN
  REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC
     `m INTER ring_carrier (conductor_order (imq_field N) n)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PROPER_IDEAL_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PROPER_IMP_RING_IDEAL) THEN
  MATCH_MP_TAC(TAUT `(~b ==> c) /\ a ==> ~(a /\ b) ==> c`) THEN
  CONJ_TAC THENL [REWRITE_TAC[PSUBSET] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PROPER_IDEAL; RING_IDEAL; IMQ_ORDER_CLAUSES; INTER_SUBSET;
              IN_INTER] THEN
  MP_TAC(ISPEC `conductor_order (imq_field N) n` RING_0) THEN
  MP_TAC(ISPEC `conductor_order (imq_field N) n` RING_ADD) THEN
  MP_TAC(ISPEC `conductor_order (imq_field N) n` RING_MUL) THEN
  MP_TAC(ISPECL [`conductor_order (imq_field N) n`; `P:complex->bool`]
    IN_RING_IDEAL_0) THEN
  ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN
  ASM_SMT_TAC[CMU_ORDER_ALGEBRAIC_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of Delta(a) / Delta(a P) at the places above the norm p of P. *)
(* An invertible ideal of an order is a lattice.                             *)
(* ------------------------------------------------------------------------- *)

let CMU_INVERTIBLE_LATTICE = prove
 (`!N n a.
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) a
        ==> ring_ideal (conductor_order (imq_field N) n) a /\
            a SUBSET ring_carrier (conductor_order (imq_field N) n) /\
            complex_lattice a /\ ~(lattice_delta a = Cx(&0))`,
  ASM_SMT_TAC[INVERTIBLE_IDEAL_IMP_NONZERO; IMQ_ORDER_CLAUSES;
    IMQ_ORDER_IDEAL_LATTICE; LATTICE_DELTA_NONZERO]);;

let CMU_QUOTIENT_INTEGRAL = prove
 (`!N n p a P v m.
        squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,n) /\
        invertible_ideal (conductor_order (imq_field N) n) a /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        Cx(&p) IN m
        ==> lattice_delta a /
            lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)
            IN v`,
  ASM_SMT_TAC[CMU_LATTICE_QUOTIENT_INTEGRAL; CMU_INVERTIBLE_LATTICE;
    IMQ_ORDER_PRIME_SUBLATTICE; ALGEBRAIC_PLACE;
    IMQ_ORDER_LATTICE_J_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* The chain a, a P, a P^2, ...: the quotient Delta(a) / Delta(a P^(e+1)) is *)
(* the product of Delta(a) / Delta(a P) and Delta(a P) / Delta((a P) P^e).   *)
(* So Delta(a) / Delta(a P^e) lies in v, and it lies in m if e > 0 and       *)
(* Delta(a) / Delta(a P) lies in m. For a principal ideal (x), x /= 0, the   *)
(* lattice a (x) is x a, and Delta(a) / Delta(x a) = x^12.                   *)
(* ------------------------------------------------------------------------- *)

let CMU_CHAIN = prove
 (`!N n p P v m.
        squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,n) /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        Cx(&p) IN m
        ==> !e a. invertible_ideal (conductor_order (imq_field N) n) a
                  ==> lattice_delta a /
                      lattice_delta
                       (ideal_prod (conductor_order (imq_field N) n) a
                         (ideal_pow (conductor_order (imq_field N) n) P e))
                      IN v /\
                      (~(e = 0) /\
                       lattice_delta a /
                       lattice_delta
                        (ideal_prod (conductor_order (imq_field N) n) a P)
                       IN m
                       ==> lattice_delta a /
                           lattice_delta
                            (ideal_prod (conductor_order (imq_field N) n) a
                              (ideal_pow (conductor_order (imq_field N) n)
                                         P e))
                           IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALGEBRAIC_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `a:complex->bool` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CMU_INVERTIBLE_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[ideal_pow; IDEAL_PROD_CARRIER; COMPLEX_DIV_REFL;
                 ALGEBRAIC_INTEGER_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[ideal_pow; NOT_SUC] THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CMU_QUOTIENT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `b = ideal_prod (conductor_order (imq_field N) n) a P` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `invertible_ideal (conductor_order (imq_field N) n) b`
  ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    ASM_SIMP_TAC[INVERTIBLE_IDEAL_PROD; IMQ_ORDER_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_prod (conductor_order (imq_field N) n) a
     (ideal_prod (conductor_order (imq_field N) n) P
       (ideal_pow (conductor_order (imq_field N) n) P e)) =
    ideal_prod (conductor_order (imq_field N) n) b
     (ideal_pow (conductor_order (imq_field N) n) P e)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_ASSOC; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:complex->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `b:complex->bool`]
    CMU_INVERTIBLE_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lattice_delta a /
    lattice_delta
     (ideal_prod (conductor_order (imq_field N) n) b
       (ideal_pow (conductor_order (imq_field N) n) P e)) =
    lattice_delta b /
    lattice_delta
     (ideal_prod (conductor_order (imq_field N) n) b
       (ideal_pow (conductor_order (imq_field N) n) P e)) *
    lattice_delta a / lattice_delta b`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(lattice_delta b = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[]]);;

let CMU_PRINCIPAL_QUOTIENT = prove
 (`!N n a (x:complex).
        squarefree N /\ ~(n = 0) /\
        invertible_ideal (conductor_order (imq_field N) n) a /\
        x IN ring_carrier (conductor_order (imq_field N) n) /\ ~(x = Cx(&0))
        ==> lattice_delta a /
            lattice_delta
             (ideal_prod (conductor_order (imq_field N) n) a
               (ideal_generated (conductor_order (imq_field N) n) {x})) =
            x pow 12`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL CMU_INVERTIBLE_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_prod (conductor_order (imq_field N) n) a
      (ideal_generated (conductor_order (imq_field N) n) {x}) =
    IMAGE (\y. x * y) a`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IDEAL_PROD_COMM; IDEAL_GENERATED_SUBSET; IMQO_PROD_SCALE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_DELTA_SCALE] THEN
  SUBGOAL_THEN `~((x:complex) pow 12 = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(lattice_delta a = Cx(&0))` THEN
  SPEC_TAC(`(x:complex) pow 12`,`w:complex`) THEN
  SPEC_TAC(`lattice_delta a`,`d:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A generator x of a power of P is a unit at the places above the conjugate *)
(* of P, for an ideal P of prime norm p that does not divide 2 n N: x in m   *)
(* would give P inside cnj(P), and the two are distinct maximal ideals. The  *)
(* maximal ideal of a place is a prime ideal of its ring: it contains x if   *)
(* it contains a power of x.                                                 *)
(* ------------------------------------------------------------------------- *)

let CMU_PLACE_POW = prove
 (`!v m (x:complex) n.
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        x IN v /\ x pow n IN m
        ==> x IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(x:complex) pow n IN m` THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow; ALGEBRAIC_PLACE] THEN
  ASM_MESON_TAC[ALGEBRAIC_PLACE]);;

let CMU_GENERATOR_UNIT = prove
 (`!N n p P e (x:complex) v m.
        squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,2 * n * N) /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p /\
        ideal_pow (conductor_order (imq_field N) n) P e =
        ideal_generated (conductor_order (imq_field N) n) {x} /\
        x IN ring_carrier (conductor_order (imq_field N) n) /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        IMAGE cnj P SUBSET m
        ==> ~(x IN m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_RMUL] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_PRIME_SPLIT) THEN
  ASM_REWRITE_TAC[COPRIME_RMUL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`]
    IMQ_ORDER_IDEAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `~(IMAGE cnj P = {Cx(&0)})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `cnj(Cx(&p)) IN IMAGE cnj P` MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING; CNJ_CX; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `p:num`;
    `ring_carrier(conductor_order (imq_field N) n)`;
    `IMAGE cnj (P:complex->bool)`] IMQ_ORDER_PRIME_SUBLATTICE) THEN
  MP_TAC(SPECL
   [`N:num`; `n:num`; `p:num`;
    `ring_carrier(conductor_order (imq_field N) n)`;
    `P:complex->bool`] IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_SIMP_TAC[INVERTIBLE_IDEAL_CARRIER; IMQ_ORDER_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `IMAGE cnj (P:complex->bool)`]
    CMU_PRIME_IDEAL_MAXIMAL) THEN
  MP_TAC(SPEC_ALL CMU_PRIME_IDEAL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `P SUBSET IMAGE cnj P` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`conductor_order (imq_field N) n`; `IMAGE cnj (P:complex->bool)`;
      `P:complex->bool`; `e:num`] IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_MINIMAL;
      CMU_PLACE_INTER_ORDER];
    ALL_TAC] THEN
  ASM_SMT_TAC[maximal_ideal; PSUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Delta(a) / Delta(a P) is a unit at the places above the conjugate of P    *)
(* (Hasse, Satz 10): P^e = (x) with e > 0, Delta(a) / Delta(a P^e) = x^12,   *)
(* and x is a unit there.                                                    *)
(* ------------------------------------------------------------------------- *)

let CMU_QUOTIENT_UNIT = prove
 (`!N n p a P v m.
        squarefree N /\ ~(n = 0) /\ prime p /\ coprime(p,2 * n * N) /\
        invertible_ideal (conductor_order (imq_field N) n) a /\
        ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
        ideal_norm (conductor_order (imq_field N) n) P = p /\
        valuation_subring algebraic_numbers v /\
        maximal_ideal (subring_generated algebraic_numbers v) m /\
        IMAGE cnj P SUBSET m
        ==> lattice_delta a /
            lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)
            IN v /\
            ~(lattice_delta a /
              lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)
              IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p,n)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(p,2 * n * N)` THEN SIMP_TAC[COPRIME_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&p) IN m` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMQ_ORDER_IDEAL_NORM; FUN_IN_IMAGE; CNJ_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CMU_QUOTIENT_INTEGRAL];
    DISCH_TAC THEN DISCH_TAC] THEN
  MP_TAC(SPEC_ALL IMQ_ORDER_PRIME_SUBLATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `P:complex->bool`]
    IMQ_ORDER_INVERTIBLE_POW_PRINCIPAL) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `x:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CMU_CHAIN) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:num`; `a:complex->bool`]) THEN
  ASM_SMT_TAC[CMU_PRINCIPAL_QUOTIENT; CMU_PLACE_POW; ALGEBRAIC_PLACE;
    CMU_ORDER_ALGEBRAIC_INTEGER; CMU_GENERATOR_UNIT; COMPLEX_POW_EQ_0;
      COMPLEX_MUL_LZERO]);;

let IMQ_ORDER_DISCRIMINANT_QUOTIENT_UNIT = prove
 (`!N n p a P v m.
      squarefree N /\ (N == 3) (mod 4) /\ ODD n /\
      prime p /\ coprime(p,2 * n * N) /\
      invertible_ideal (conductor_order (imq_field N) n) a /\
      ring_ideal (conductor_order (imq_field N) n) P /\ ~(P = {Cx(&0)}) /\
      ideal_norm (conductor_order (imq_field N) n) P = p /\
      valuation_subring algebraic_numbers v /\
      maximal_ideal (subring_generated algebraic_numbers v) m /\
      IMAGE cnj P SUBSET m
      ==> lattice_delta a /
          lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)
          IN v /\
          ~(lattice_delta a /
            lattice_delta (ideal_prod (conductor_order (imq_field N) n) a P)
            IN m)`,
  ASM_SMT_TAC[CMU_QUOTIENT_UNIT]);;
