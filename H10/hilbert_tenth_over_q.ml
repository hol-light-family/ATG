(* ========================================================================= *)
(* Hilbert's tenth problem over Q: the integers form a Diophantine subset    *)
(* of the rational numbers.                                                  *)
(*                                                                           *)
(* The route is that of M. Bhargava and A. Burungale, "A Diophantine         *)
(* definition of Z in Q" (arXiv 2611.16130) and "Hilbert's tenth problem     *)
(* over number fields" (arXiv 2612.08971), with these differences: the       *)
(* curve is y^2 = x^3 - d^2 x over F = Q(sqrt 2), d = 75 - 53 sqrt 2, in     *)
(* the place of Q(sqrt 13) and (1 + sqrt 13)/2; the primes of the local      *)
(* tests are those that are 1 modulo 8 and 3 modulo 7; all local arguments   *)
(* are at precision one; the integer behind a point is recovered as in       *)
(* Proposition 4.2 of the second paper, by a congruence at the prime 3; and  *)
(* the height estimate, Proposition 3.1 of the first paper, is replaced by   *)
(* a consequence of the abc conjecture. doc/ROUTE_H10.md follows the proof   *)
(* step by step and compares it with the literature.                         *)
(*                                                                           *)
(* The proof uses three theorems about integers and rational numbers that    *)
(* are proved in other parts of the library:                                 *)
(*                                                                           *)
(* - H10_HEIGHT_BOUND (H10/squaring.ml): some C has the property             *)
(*   h10_height_bound C of H10/inputs.ml, a bound for the height of a        *)
(*   rational number by a multiple of its contact primes (H10/contact.ml).   *)
(*   It is ABC_ODD_CONTACT_SEXTIC_DIVIDES of ABC/abc_app_odd_radical.ml, a   *)
(*   consequence of the abc conjecture, which is a theorem of this library   *)
(*   (ABC_RATIONAL_REDUCTION of ABC/abc_rational_deduction.ml). It is used   *)
(*   in H10/squaring.ml and H10/integers.ml.                                 *)
(* - GREEN_TAO_CLASS_17_MOD_56 (Sieve/gt_residue_class.ml): the primes       *)
(*   that are 1 modulo 8 and 3 modulo 7 contain arithmetic progressions of   *)
(*   every length beyond every bound, the Green-Tao theorem in a residue     *)
(*   class. It is used in H10/complete.ml.                                   *)
(* - CONGRUENT_TWIST_POINTS (H10/twist7points.ml): the rational-point        *)
(*   assertion of Theorem 2.3 of the first paper, for one n > 0 without      *)
(*   further condition on n. It is used in H10/sqdenom.ml. It follows from   *)
(*   the genus criterion of Y. Tian, X. Yuan and S. Zhang for congruent      *)
(*   numbers D = 7 (mod 8) ("Genus periods, genus points and congruent       *)
(*   number problem", Asian J. Math. 21 (2017), the first of the two sums    *)
(*   of its criterion for n = 7 (mod 8)): a squarefree D = 7 (mod 8) is a    *)
(*   congruent number if the sum, over the factorizations D = d0 d1 ... dr   *)
(*   with d0 = 7 and d1, ..., dr = 1 modulo 8, of the products of the        *)
(*   numbers of squares in the class groups of the fields Q(sqrt(-d_i)) is   *)
(*   odd (TYZ7_GENUS_CRITERION of Congruent/comparison.ml; the sum is        *)
(*   tyz7_genus_sum of Elliptic/tyzgenus7.ml). The points are derived from   *)
(*   it in H10/twist7points.ml: by Redei's theorem the criterion takes a     *)
(*   form in Legendre symbols (TYZ7_REDEI_CRITERION); the construction in    *)
(*   the proof of Theorem 2.3, with one more prime, gives n = 7 (mod 8)      *)
(*   such that the criterion applies to n and to n k; and a 2-descent        *)
(*   shows that the two curves have points with x in j times the squares.    *)
(*                                                                           *)
(* The criterion is proved in the directory Congruent/,                      *)
(* with the Heegner points of level 64 on E: y^2 = x^3 - x and of level 32   *)
(* on A: y^2 = x^3 + 4x for the fields Q(sqrt(-N)), N = 7 (mod 8). By the    *)
(* induction of Tian, Yuan and Zhang (Congruent/criterion.ml) it follows     *)
(* from the action of the Frobenius automorphisms and of complex             *)
(* conjugation on these points, with a relation at a prime above 2           *)
(* (Congruent/heegnerfamily.ml, Congruent/heegnergalois.ml), and from a      *)
(* comparison (Congruent/comparison.ml): for squarefree d0 d1 with d0 = 7    *)
(* and d1 = 1 modulo 8, up to a point of finite order, an odd multiple of    *)
(* the sum of the points of Q(sqrt(-d0 d1)), twisted by the genus            *)
(* character of d1, is 2^omega(d1) l times the trace of the points of        *)
(* Q(sqrt(-d0)), where l has the parity of the genus sum of d1, the sum      *)
(* of the same kind over the factorizations of d1 into factors that are      *)
(* 1 modulo 8. The comparison has three parts. The modularity of twisted     *)
(* traces: the traces, over the Heegner points of level 32 and               *)
(* discriminant -d0 d with the genus character of d0, of a harmonic          *)
(* function on X_0(32), the completed Weierstrass zeta function at the       *)
(* Eichler integral of the newform of level 32, are the coefficients of      *)
(* a weakly holomorphic vector valued modular form of weight 3/2, by a       *)
(* theta lift with the kernel of Kudla and Millson                           *)
(* (Congruent/heegnertraceform.ml); the scalar projection of such a form     *)
(* is determined by its principal part up to two forms, which gives a        *)
(* linear relation between the traces whose coefficients contain             *)
(* tunnell_sum d1, the number of the solutions of 2x^2 + y^2 + 8z^2 = d1     *)
(* counted with the sign (-1)^z (Congruent/traceidentity.ml). The theorem    *)
(* of Schneider and Lang (Baker/schneider_lang.ml), in the form of a         *)
(* theorem on elliptic functions of the third kind                           *)
(* (Baker/weierstrass_third_kind.ml): when an integer combination of such    *)
(* traces is an algebraic number, the corresponding combination of           *)
(* Heegner points of A has finite order (Congruent/tracetorsion.ml). And     *)
(* the arithmetic of Tunnell's form 2x^2 + y^2 + 8z^2: for squarefree        *)
(* d = 1 (mod 8), tunnell_sum d is 2 * 2^omega(d) times a number of the      *)
(* parity of the genus sum of d (Congruent/tunnellparity.ml).                *)
(*                                                                           *)
(* The theorems of this file ("Diophantine" in the sense of                  *)
(* Elliptic/diophantine.ml):                                                 *)
(*                                                                           *)
(* - H10Q_INTEGERS_DIOPHANTINE: Z is a Diophantine subset of Q.              *)
(*   H10Q_INTEGERS_POLYNOMIAL: the same with one polynomial ph with integer  *)
(*   coefficients (a zterm): a real number b is an integer iff ph has a      *)
(*   rational zero x with x_0 = b.                                           *)
(* - H10Q_SQUARING_RELATION, H10Q_INTEGERS_RELATION: the two relations of    *)
(*   H10/defs.ml behind this. For all large m0 the relation h10_sq m0        *)
(*   between the tuples of two points is Diophantine over Q and holds        *)
(*   exactly for the pairs of indices (n, n^2). For a suitable N3 and all    *)
(*   large m1, the numbers b with h10_int m1 N3 b n for some n are exactly   *)
(*   the integers.                                                           *)
(* - H10Q_INTEGERS_MODEL, H10Q_INTEGERS_MODEL_RING: the points [n]P0 of the  *)
(*   curve, coded by tuples of five rationals (h10_enc n), are a Diophantine *)
(*   model of the ring Z over Q: the set of the codes and the graphs of      *)
(*   addition and of multiplication are Diophantine. Here P0 = [2]B for a    *)
(*   point B (h10_base) such that the multiples of B are the points [m]Q, Q  *)
(*   in E(F), for some m > 0; B is fixed by the choice operator.             *)
(*                                                                           *)
(* The undecidability of Hilbert's tenth problem over Q follows from the     *)
(* first theorem by the classical argument: a Diophantine definition of Z    *)
(* in Q carries the undecidability of the problem over Z, the theorem of     *)
(* M. Davis, H. Putnam, J. Robinson and Y. Matiyasevich, over to Q. That     *)
(* step is not part of the load of this file. H10/undecidability.ml, which   *)
(* loads this file, formalizes it as far as "not Delta-1 in the standard     *)
(* model of arithmetic" (H10Q_NOT_DELTA1).                                   *)
(*                                                                           *)
(* This file loads the parts of the proof in the order of a cold load: the   *)
(* Green-Tao theorem, the proof of the abc conjecture with its consequence   *)
(* for the sextic, then the files of this directory that it needs, which     *)
(* load the proof of the genus criterion where they use it                   *)
(* (H10/twist7points.ml). It proves the six theorems of the list above,      *)
(* which put the parts together; the Diophantine relations behind the first  *)
(* of them and behind the model are those of H10/dioph.ml, and the second    *)
(* follows from the first by DIOPHANTINE_RATIONAL_ZTERM of H10/zterm.ml.     *)
(* ========================================================================= *)

needs "Multivariate/make_complex.ml";;
needs "Sieve/gt_residue_class.ml";;
needs "ABC/abc_conjecture.ml";;
needs "ABC/abc_app_odd_radical.ml";;

(* The files of ABC/ leave type_invention_error on; the files of the proof   *)
(* are read in the state in which HOL Light starts.                          *)

type_invention_error := false;;
needs "H10/zterm.ml";;
needs "H10/dioph.ml";;
needs "H10/twistpoints.ml";;
needs "H10/twist7points.ml";;
needs "Congruent/comparison.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The integers are a Diophantine subset of Q.                               *)
(* ------------------------------------------------------------------------- *)

let H10Q_INTEGERS_DIOPHANTINE = prove
 (`diophantine rational_field {a:1->real | integer(a one)}`,
  MATCH_MP_TAC(MESON[]
   `(?S. diophantine rational_field S /\
         S SUBSET {a:1->real | integer(a one)} /\
         S = {a:1->real | integer(a one)})
    ==> diophantine rational_field {a:1->real | integer(a one)}`) THEN
  X_CHOOSE_THEN `N3:num` STRIP_ASSUME_TAC H10_N3_EXISTS THEN
  X_CHOOSE_THEN `m0:num` (MP_TAC o SPEC `m0:num`) H10_SQ_SOUND THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  X_CHOOSE_THEN `m1:num` (MP_TAC o SPECL [`m1:num`; `N3:num`])
    H10_INT_SOUND THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(LABEL_TAC "isnd") THEN
  X_CHOOSE_THEN `R:((1+h10coord)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rcmp")))
   (SPEC_ALL H10_INT_DIOPHANTINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rsnd") THEN
  MP_TAC(ISPECL [`h10_enc`; `R:((1+h10coord)->real)->bool`]
    RATIONAL_INTEGERS_DIOPHANTINE_OF_RELATION) THEN
  ASM_SMT_TAC[H10COORD_FINITE; H10_GAMMA_DIOPHANTINE; H10_SQ_COMPLETE;
    H10_INT_COMPLETE]);;

let H10Q_INTEGERS_POLYNOMIAL = prove
 (`?ph. !b. integer b <=>
            ?x. (!j. rational(x j)) /\ x 0 = b /\ zval_real x ph = &0`,
  MP_TAC(MATCH_MP DIOPHANTINE_RATIONAL_ZTERM H10Q_INTEGERS_DIOPHANTINE) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The two relations of the proof. For all large m0 the squaring relation    *)
(* h10_sq m0 between the tuples of two points is Diophantine over Q and is   *)
(* the graph of squaring on the indices; for a suitable N3 and all large     *)
(* m1 the numbers b with h10_int m1 N3 b n for some n are the integers.      *)
(* ------------------------------------------------------------------------- *)

let H10Q_SQUARING_RELATION = prove
 (`?M. !m0. M <= m0
            ==> diophantine rational_field
                 {a:(h10coord+h10coord)->real |
                    ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                            h10_sq m0 (h10_pt n1,h10_pt n2)} /\
                {a:(h10coord+h10coord)->real |
                   ?n1 n2. a = dio_join (h10_enc n1) (h10_enc n2) /\
                           h10_sq m0 (h10_pt n1,h10_pt n2)} =
                {a | ?n. a = dio_join (h10_enc n) (h10_enc(n pow 2))}`,
  X_CHOOSE_TAC `M:num` H10_SQ_SOUND THEN
  EXISTS_TAC `M:num` THEN ASM_SMT_TAC[H10_SQ_DIOPHANTINE; H10_SQ_COMPLETE]);;

let H10Q_INTEGERS_RELATION = prove
 (`?M N3. 0 < N3 /\
          !m1. M <= m1
               ==> {a:1->real | ?n. h10_int m1 N3 (a one) n} =
                   {a | integer(a one)}`,
  X_CHOOSE_TAC `M:num` H10_INT_SOUND THEN
  X_CHOOSE_THEN `N3:num` STRIP_ASSUME_TAC H10_N3_EXISTS THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `N3:num`] THEN ASM_SMT_TAC[H10_INT_COMPLETE;
    int_tybij]);;

(* ------------------------------------------------------------------------- *)
(* The Diophantine model of the ring Z over Q.                               *)
(* ------------------------------------------------------------------------- *)

let H10Q_INTEGERS_MODEL = prove
 (`dio_model rational_field h10_enc`,
  ASM_SMT_TAC[H10_SQ_COMPLETE; H10_SQ_SOUND; LE_REFL; H10_PREMODEL;
    DIO_MODEL_PREMODEL; EQ_IMP; SUBSET_ANTISYM; H10_SQ_SUBSET_SQUARES;
    H10_SQUARES_SUBSET_SQ]);;

let H10Q_INTEGERS_MODEL_RING = prove
 (`FINITE(:h10coord) /\
   (!m n. h10_enc m = h10_enc n ==> m = n) /\
   diophantine rational_field {a:h10coord->real | ?n. a = h10_enc n} /\
   diophantine rational_field
    {a:((h10coord+h10coord)+h10coord)->real |
       ?m n. a = dio_join (dio_join (h10_enc m) (h10_enc n))
                          (h10_enc(m + n))} /\
   diophantine rational_field
    {a:((h10coord+h10coord)+h10coord)->real |
       ?m n. a = dio_join (dio_join (h10_enc m) (h10_enc n))
                          (h10_enc(m * n))}`,
  ASM_SMT_TAC[H10COORD_FINITE; H10_ENC_INJ; H10_GAMMA_DIOPHANTINE;
    H10_ADD_DIOPHANTINE; H10Q_INTEGERS_MODEL; DIO_MODEL_MUL]);;
