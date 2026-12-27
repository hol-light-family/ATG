(* ========================================================================= *)
(* A primitive sum of two squares that is an odd power: Gaussian integers.   *)
(*                                                                           *)
(* For odd n and coprime integers x, y with x + y odd and x^2 + y^2 = z^n    *)
(* there are coprime integers a, b with (a + b i)^n = x + y i and            *)
(* a^2 + b^2 = z.                                                            *)
(*                                                                           *)
(* Gaussian integers are complex numbers with integer coordinates, as in     *)
(* Baker/lebesgue.ml; the root extraction is GAUSSIAN_COPRIME_POW of that    *)
(* file (coprime factors of an odd power in the UFD of Gaussian integers).   *)
(*                                                                           *)
(* Main result: PBEAL_GAUSSIAN_POWER. Auxiliary: PBEAL_GAUSSIAN_BEZOUT (the  *)
(* norm x^2 + y^2 and 2 x are coprime, so x + y i and its conjugate are      *)
(* coprime), PBEAL_GAUSSIAN_ROOT (the root, for integer reals),              *)
(* PBEAL_GAUSSIAN_NORM (the norm of the root), PBEAL_GAUSSIAN_COMMON_DIVISOR *)
(* (a common integer divisor of the coordinates of the root divides x, y).   *)
(*                                                                           *)
(* Proofs: the conjugates are shown coprime by an explicit Bezout identity   *)
(* p (x^2 + y^2) + q (2 x) = 1 over the integers; a^2 + b^2 = z from the     *)
(* norms and injectivity of odd powers on the reals.                         *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The norm and twice the first coordinate are coprime integers.             *)
(* ------------------------------------------------------------------------- *)

let PBEAL_GAUSSIAN_BEZOUT = prove
 (`!(x:int) (y:int).
        coprime(x,y) /\ ~(&2 divides (x + y))
        ==> ?(p:int) (q:int). (x pow 2 + y pow 2) * p + (&2 * x) * q = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM int_coprime] THEN
  SUBGOAL_THEN `coprime(x + y:int,&2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INT_COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:int) pow 2 + y pow 2 = (x + y) pow 2 - &2 * x * y`
  SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y d:int. coprime(x,y) /\ coprime(x + y,d)
                ==> coprime((x + y) pow 2 - d * x * y,d * x)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The root extraction, for real numbers that are integers.                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_GAUSSIAN_ROOT = prove
 (`!x y z p q n.
        ODD n /\ integer x /\ integer y /\ integer z /\
        integer p /\ integer q /\
        (x pow 2 + y pow 2) * p + (&2 * x) * q = &1 /\
        x pow 2 + y pow 2 = z pow n
        ==> ?a. gaussian_integer a /\ Cx x + ii * Cx y = a pow n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GAUSSIAN_COPRIME_POW THEN
  MAP_EVERY EXISTS_TAC [`Cx x - ii * Cx y`; `Cx z`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GAUSSIAN_INTEGER_TAC;
    GAUSSIAN_INTEGER_TAC;
    GAUSSIAN_INTEGER_TAC;
    MAP_EVERY EXISTS_TAC
     [`Cx p * (Cx x - ii * Cx y) + Cx q`; `Cx q`] THEN
    REPEAT CONJ_TAC THENL
     [GAUSSIAN_INTEGER_TAC; GAUSSIAN_INTEGER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(x pow 2 + y pow 2) * p + (&2 * x) * q = &1` THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_MUL; CX_POW] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[GSYM CX_POW] THEN
    UNDISCH_THEN `x pow 2 + y pow 2 = z pow n` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CX_ADD; CX_POW] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING]);;

let PBEAL_GAUSSIAN_NORM = prove
 (`!a x y z n.
        ODD n /\ a pow n = Cx x + ii * Cx y /\
        x pow 2 + y pow 2 = z pow n
        ==> Re a pow 2 + Im a pow 2 = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ_ODD THEN
  EXISTS_TAC `n:num` THEN ASM_SMT_TAC[COMPLEX_SQNORM; COMPLEX_NORM_POW;
    REAL_POW_POW; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II]);;

(* ------------------------------------------------------------------------- *)
(* A common integer divisor of the coordinates of a divides those of a^n.    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_GAUSSIAN_COMMON_DIVISOR = prove
 (`!a x y d a1 b1 n.
        ~(n = 0) /\ a pow n = Cx x + ii * Cx y /\
        integer d /\ integer a1 /\ integer b1 /\
        Re a = d * a1 /\ Im a = d * b1
        ==> ?x1 y1. integer x1 /\ integer y1 /\ x = d * x1 /\ y = d * y1`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = Cx d pow (n - 1) * (Cx a1 + ii * Cx b1) pow n` THEN
  SUBGOAL_THEN `gaussian_integer g` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN GAUSSIAN_INTEGER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Cx x + ii * Cx y = Cx d * g` ASSUME_TAC THENL
   [UNDISCH_THEN `a pow n = Cx x + ii * Cx y` (SUBST1_TAC o SYM) THEN
    EXPAND_TAC "g" THEN
    SUBGOAL_THEN `a = Cx d * (Cx a1 + ii * Cx b1)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN
      ASM_REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_ASSOC; complex_pow];
    ALL_TAC] THEN
  ASM_SMT_TAC[gaussian_integer; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
    IM_MUL_II; RE_MUL_CX; IM_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_GAUSSIAN_POWER = prove
 (`!(x:int) (y:int) (z:int) (n:num).
        ODD n /\ coprime(x,y) /\ ~(&2 divides (x + y)) /\
        x pow 2 + y pow 2 = z pow n
        ==> ?(a:int) (b:int).
               (Cx(real_of_int a) + ii * Cx(real_of_int b)) pow n =
               Cx(real_of_int x) + ii * Cx(real_of_int y) /\
               a pow 2 + b pow 2 = z /\ coprime(a,b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_GAUSSIAN_BEZOUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int` MP_TAC)) THEN
  UNDISCH_TAC `(x:int) pow 2 + y pow 2 = z pow n` THEN
  REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th; int_of_num_th] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`real_of_int x`; `real_of_int y`; `real_of_int z`;
                `real_of_int p`; `real_of_int q`; `n:num`]
        PBEAL_GAUSSIAN_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INTEGER_REAL_OF_INT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gaussian_integer]) THEN
  SUBGOAL_THEN
   `?(a:int) (b:int). real_of_int a = Re al /\ real_of_int b = Im al`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`int_of_real(Re al)`; `int_of_real(Im al)`] THEN
    ASM_REWRITE_TAC[GSYM int_rep];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PBEAL_GAUSSIAN_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[INT_COPRIME] THEN X_GEN_TAC `d:int` THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a1:int`)
                             (X_CHOOSE_TAC `b1:int`)) THEN
  MP_TAC(SPECL [`al:complex`; `real_of_int x`; `real_of_int y`;
                `real_of_int d`; `real_of_int a1`; `real_of_int b1`; `n:num`]
        PBEAL_GAUSSIAN_COMMON_DIVISOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:real` (X_CHOOSE_THEN `y1:real`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM int_divides] THEN
  UNDISCH_TAC `coprime(x:int,y)` THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[int_divides] THEN CONJ_TAC THENL
   [EXISTS_TAC `int_of_real x1`; EXISTS_TAC `int_of_real y1`] THEN
  ASM_SMT_TAC[int_rep]);;
