(* ========================================================================= *)
(* Singular moduli of the orders of imaginary quadratic fields, and the      *)
(* theta coordinates at the neighbours of the Heegner points.                *)
(*                                                                           *)
(* An invertible ideal j of the order O_n = conductor_order (imq_field N) n  *)
(* of conductor n of Q(sqrt(-N)) is a lattice a (Z z + Z), where z is a      *)
(* point of the upper half-plane and a root of a quadratic equation with     *)
(* integer coefficients (IMQ_ORDER_INVERTIBLE_IDEAL_FORM of                  *)
(* Congruent/imqproper.ml), and its invariant is lattice_j j = j(z)          *)
(* (LATTICE_J_TAU of Modular/lattice_functions.ml). With                     *)
(* KLEIN_J_QUADRATIC_INTEGRAL of Modular/singular_moduli.ml:                 *)
(*                                                                           *)
(*   IMQ_ORDER_LATTICE_J_INTEGRAL: the invariant j of an invertible ideal of *)
(*     an order of Q(sqrt(-N)) is an algebraic integer.                      *)
(*                                                                           *)
(* The points of Congruent/heegnertau.ml: for a point z with                 *)
(* heegner_tau N n k c z (a point of level 2^k for the order O_n and the     *)
(* class c) and i <= k, the value j(2^i z) is the invariant of an invertible *)
(* ideal of O_n (HEEGNER_TAU_KLEIN_J). Hence, with s = fermat_s and          *)
(* t = fermat_t the theta coordinates of Modular/fermat_theta.ml:            *)
(*                                                                           *)
(*   HEEGNER_TAU_KLEIN_J_INTEGRAL: j(2^i z) is an algebraic integer for      *)
(*     i <= k.                                                               *)
(*   HEEGNER_TAU_NEIGHBOUR_FERMAT_INTEGRAL: for k >= 3 and every prime p,    *)
(*     the numbers 2 s, 2 / s, 2 t, 2 / t are algebraic integers at the      *)
(*     neighbours p z and (z + i) / p of z.                                  *)
(*                                                                           *)
(* For the last theorem: j(8 z) is an algebraic integer, hence so are        *)
(* j(8 p z) = j(p (8 z)) and j(8 (z + i) / p) = j((8 z + 8 i) / p) by        *)
(* KLEIN_J_HECKE_INTEGRAL, and FERMAT_THETA_ALGEBRAIC_INTEGER applies at the *)
(* points p z and (z + i) / p.                                               *)
(*                                                                           *)
(* Sources: H. Hasse, Neue Begruendung der komplexen Multiplikation I        *)
(* (1927), Satz 8; D. A. Cox, Primes of the Form x^2 + n y^2, section 11.    *)
(* ========================================================================= *)

needs "Modular/singular_moduli.ml";;
needs "Congruent/heegnertau.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The invariant of an invertible ideal of an order.                         *)
(* ------------------------------------------------------------------------- *)

let IMQ_ORDER_LATTICE_J_INTEGRAL = prove
 (`!N n j.
      squarefree N /\ ~(n = 0) /\
      invertible_ideal (conductor_order (imq_field N) n) j
      ==> algebraic_integer(lattice_j j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`conductor_order (imq_field N) n`; `j:complex->bool`]
    INVERTIBLE_IDEAL_IMP_NONZERO) THEN
  ASM_REWRITE_TAC[IMQ_ORDER_CLAUSES] THEN ASM_SMT_TAC[IMQ_ORDER_IDEAL_LATTICE;
    COMPLEX_LATTICE_TAU; LATTICE_J_TAU;
    IMQ_ORDER_INVERTIBLE_IDEAL_FORM; KLEIN_J_QUADRATIC_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* The points of level 2^k and their neighbours of prime index.              *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TAU_KLEIN_J_INTEGRAL = prove
 (`!N n k c z i.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ i <= k
      ==> algebraic_integer(klein_j(Cx(&2 pow i) * z))`,
  ASM_SMT_TAC[HEEGNER_TAU_KLEIN_J; IMQ_ORDER_LATTICE_J_INTEGRAL]);;

let HEEGNER_TAU_NEIGHBOUR_FERMAT_INTEGRAL = prove
 (`!N n k c z p i.
      squarefree N /\ (N == 7) (mod 8) /\ ODD n /\
      c IN group_carrier(picard_group(conductor_order (imq_field N) n)) /\
      heegner_tau N n k c z /\ 3 <= k /\ prime p
      ==> algebraic_integer(Cx(&2) * fermat_s(Cx(&p) * z)) /\
          algebraic_integer(Cx(&2) * inv(fermat_s(Cx(&p) * z))) /\
          algebraic_integer(Cx(&2) * fermat_t(Cx(&p) * z)) /\
          algebraic_integer(Cx(&2) * inv(fermat_t(Cx(&p) * z))) /\
          algebraic_integer(Cx(&2) * fermat_s((z + Cx(&i)) / Cx(&p))) /\
          algebraic_integer(Cx(&2) * inv(fermat_s((z + Cx(&i)) / Cx(&p)))) /\
          algebraic_integer(Cx(&2) * fermat_t((z + Cx(&i)) / Cx(&p))) /\
          algebraic_integer(Cx(&2) * inv(fermat_t((z + Cx(&i)) / Cx(&p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HEEGNER_TAU_IN_UPPER_HALFPLANE) THEN
  SUBGOAL_THEN `&0 < (&p:real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&p) * z IN upper_halfplane /\
    (z + Cx(&i)) / Cx(&p) IN upper_halfplane /\
    Cx(&8) * z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX;
      REAL_ADD_RID; REAL_LT_MUL; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_integer(klein_j(Cx(&8) * z))` ASSUME_TAC THENL
   [ASM_SMT_TAC[HEEGNER_TAU_KLEIN_J_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `Cx(&8) * z`] KLEIN_J_HECKE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `8 * i`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `algebraic_integer(klein_j(Cx(&8) * Cx(&p) * z)) /\
    algebraic_integer(klein_j(Cx(&8) * (z + Cx(&i)) / Cx(&p)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `Cx(&8) * Cx(&p) * z = Cx(&p) * Cx(&8) * z`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      CONV_TAC COMPLEX_RING;
      SUBGOAL_THEN
       `Cx(&8) * (z + Cx(&i)) / Cx(&p) =
        (Cx(&8) * z + Cx(&(8 * i))) / Cx(&p)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; complex_div] THEN
      CONV_TAC COMPLEX_RING];
    ASM_SIMP_TAC[FERMAT_THETA_ALGEBRAIC_INTEGER]]);;
