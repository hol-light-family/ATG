(* ========================================================================= *)
(* Two fourth powers and a cube: x^4 + y^4 = z^3 has no primitive solution.  *)
(*                                                                           *)
(* For nonzero coprime integers x, y the sum x^4 + y^4 is not a cube         *)
(* (PBEAL_FOURTH_PLUS_CUBE).                                                 *)
(*                                                                           *)
(* The proof uses PBEAL_GAUSSIAN_POWER (Beal/pbeal_gaussian.ml) for the      *)
(* Gaussian step and PBEAL_QUARTIC_DESCENT (Beal/pbeal_quartic_descent.ml)   *)
(* for the descent: a descent, no bound needed. The argument: x^2 + y^2 is   *)
(* odd (modulo 8), so                                                        *)
(* x^2 + i y^2 = (a + i b)^3 with coprime a, b, that is                      *)
(* a (a^2 - 3 b^2) = x^2 and (-b) (b^2 - 3 a^2) = y^2. If 3 does not divide  *)
(* a, the coprime factors a and a^2 - 3 b^2 are squares (the second is not   *)
(* minus a square modulo 3); then 3 divides b (otherwise b^2 - 3 a^2 would   *)
(* be positive as well), b = 3 c0, and -c0 and a^2 - 3 c0^2 are squares:     *)
(* u^4 - 3 v^4 = w^2, excluded by the descent. If 3 divides a, exchange the  *)
(* roles of a and -b.                                                        *)
(*                                                                           *)
(* Main results: PBEAL_FOURTH_PLUS_CUBE; PBEAL_FPC_EXTRACT (a coprime        *)
(* product m (a^2 - 3 c^2) that is a nonzero square, 3 not dividing a, has   *)
(* both factors positive squares), PBEAL_FPC_FINISH, PBEAL_FPC_PARITY,       *)
(* PBEAL_FPC_CUBE (real and imaginary part of a cube).                       *)
(*                                                                           *)
(* In PBEAL_FPC_EXTRACT the sign is settled by PBEAL_QD_SUM_SQ3 (3 divides   *)
(* a^2 + s^2 only if 3 divides a); the sign conventions follow the           *)
(* statement of PBEAL_GAUSSIAN_POWER.                                        *)
(* Priority: int (num is restored at the end of the file).                   *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_gaussian.ml";;
needs "Beal/pbeal_quartic_descent.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Coprime factors m and a^2 - 3 c^2 of a nonzero square, 3 not dividing a.  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FPC_EXTRACT = prove
 (`!m a c x:int.
        ~(x = &0) /\ coprime(m,a pow 2 - &3 * c pow 2) /\ coprime(a,&3) /\
        m * (a pow 2 - &3 * c pow 2) = x pow 2
        ==> &0 < a pow 2 - &3 * c pow 2 /\
            ?u w. &0 < u /\ m = u pow 2 /\ a pow 2 - &3 * c pow 2 = w pow 2`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `N:int = a pow 2 - &3 * c pow 2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `m:int`; `N:int`; `x:int`] PBEAL_QD_COPRIME_POW_ABS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0:int < N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `s:int`] PBEAL_QD_SUM_SQ3) THEN
    ASM_SMT_TAC[PBEAL_QD_COPRIME3; int_divides];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_MUL_POS_LT; INT_LT_POW_2; INT_LT_LE]);;

(* ------------------------------------------------------------------------- *)
(* The two equations a (a^2 - 3 b^2) = x^2, b (b^2 - 3 a^2) = y^2 with a, b  *)
(* coprime and 3 not dividing a have no solution with x, y nonzero.          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FPC_FINISH = prove
 (`!a b x y:int.
        ~(x = &0) /\ ~(y = &0) /\ coprime(a,b) /\ coprime(a,&3) /\
        a * (a pow 2 - &3 * b pow 2) = x pow 2 /\
        b * (b pow 2 - &3 * a pow 2) = y pow 2
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `a:int`; `b:int`; `x:int`] PBEAL_FPC_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`coprime(a:int,&3)`; `coprime(a:int,b)`] THEN
    SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:int`
   (X_CHOOSE_THEN `w0:int` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (K ALL_TAC)))))) THEN
  ASM_CASES_TAC `(&3:int) divides b` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`b:int`; `b:int`; `a:int`; `y:int`] PBEAL_FPC_EXTRACT) THEN
    ASM_REWRITE_TAC[NOT_IMP; PBEAL_QD_COPRIME3] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~((&3:int) divides b)`; `coprime(a:int,b)`] THEN
      REWRITE_TAC[GSYM PBEAL_QD_COPRIME3] THEN
      SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[INT_LE_POW_2]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c0:int` o GEN_REWRITE_RULE I [int_divides]) THEN
  SUBGOAL_THEN `(&3:int) divides y` MP_TAC THENL
   [ASM_SMT_TAC[PBEAL_QD_PRIME3; INT_POW_2; int_divides];
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  MP_TAC(SPECL [`--c0:int`; `a:int`; `--c0:int`; `t:int`]
    PBEAL_FPC_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~(y:int = &0)` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      UNDISCH_TAC `coprime(a:int,b)` THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `b * ((b:int) pow 2 - &3 * a pow 2) = y pow 2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int` (X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC) o
    CONJUNCT2) THEN
  MP_TAC(SPEC_ALL PBEAL_QUARTIC_DESCENT) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `coprime(a:int,&3)` THEN
    UNDISCH_THEN `(u:int) pow 2 = a` (SUBST1_TAC o SYM) THEN
    SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `coprime(a:int,b)` THEN
    UNDISCH_TAC `--c0:int = v pow 2` THEN
    UNDISCH_THEN `(u:int) pow 2 = a` (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(a:int) pow 2 - &3 * --c0 pow 2 = w pow 2` THEN
    UNDISCH_TAC `--c0:int = v pow 2` THEN
    UNDISCH_THEN `(u:int) pow 2 = a` (SUBST1_TAC o SYM) THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Parity: x^2 + y^2 is odd.                                                 *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FPC_PARITY = prove
 (`!x y z:int.
        coprime(x,y) /\ x pow 4 + y pow 4 = z pow 3
        ==> ~(&2 divides (x pow 2 + y pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW; ARITH_EQ] THEN
  ASM_CASES_TAC `(&2:int) divides x` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INTEGER_RULE
     `!d a b:int. coprime(a,b) /\ d divides a ==> coprime(d,b)`];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&2:int) divides y` THEN ASM_REWRITE_TAC[] THEN
  X_CHOOSE_TAC `m:int` (MATCH_MP PBEAL_QD_ODD_FOURTH8
    (ASSUME `~((&2:int) divides x)`)) THEN
  X_CHOOSE_TAC `n:int` (MATCH_MP PBEAL_QD_ODD_FOURTH8
    (ASSUME `~((&2:int) divides y)`)) THEN
  SUBGOAL_THEN `(&2:int) divides z` MP_TAC THENL
   [SUBGOAL_THEN `(&2:int) divides (z pow 3)` MP_TAC THENL
     [UNDISCH_THEN `(x:int) pow 4 + y pow 4 = z pow 3` (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&4 * (m + n) + &1:int` THEN INT_ARITH_TAC;
      SIMP_TAC[INT_2_DIVIDES_POW]];
    GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:int`)] THEN
  SUBGOAL_THEN `(&8:int) divides &2` MP_TAC THENL
   [REWRITE_TAC[int_divides] THEN EXISTS_TAC `(j:int) pow 3 - m - n` THEN
    UNDISCH_TAC `(x:int) pow 4 + y pow 4 = z pow 3` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    PBEAL_QD_DIVIDES_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Real and imaginary part of a cube.                                        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FPC_CUBE = prove
 (`!(A:real) (B:real) (X:real) (Y:real).
        (Cx A + ii * Cx B) pow 3 = Cx X + ii * Cx Y
        ==> A pow 3 - &3 * A * B pow 2 = X /\
            &3 * A pow 2 * B - B pow 3 = Y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(Cx A + ii * Cx B) pow 3 =
    Cx(A pow 3 - &3 * A * B pow 2) + ii * Cx(&3 * A pow 2 * B - B pow 3)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_SUB; CX_MUL; CX_POW] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; IM_MUL_II]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_FOURTH_PLUS_CUBE = prove
 (`!(x:int) (y:int) (z:int).
        ~(x = &0) /\ ~(y = &0) /\ coprime(x,y)
        ==> ~(x pow 4 + y pow 4 = z pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(x:int) pow 2`; `(y:int) pow 2`; `z:int`; `3`]
    PBEAL_GAUSSIAN_POWER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_COPRIME_POW2; PBEAL_FPC_PARITY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP PBEAL_FPC_CUBE)
     (ASSUME_TAC o CONJUNCT2)))) THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
              GSYM int_sub_th; GSYM int_eq] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(&3:int) divides a` THENL
   [MATCH_MP_TAC PBEAL_FPC_FINISH THEN
    MAP_EVERY EXISTS_TAC [`--b:int`; `a:int`; `y:int`; `x:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a:int,b)` THEN CONV_TAC INTEGER_RULE;
      MAP_EVERY UNDISCH_TAC [`(&3:int) divides a`; `coprime(a:int,b)`] THEN
      SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `&3 * (a:int) pow 2 * b - b pow 3 = y pow 2` THEN
      CONV_TAC INT_RING;
      UNDISCH_TAC `(a:int) pow 3 - &3 * a * b pow 2 = x pow 2` THEN
      CONV_TAC INT_RING];
    MATCH_MP_TAC PBEAL_FPC_FINISH THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `--b:int`; `x:int`; `y:int`] THEN
    ASM_REWRITE_TAC[PBEAL_QD_COPRIME3] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a:int,b)` THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(a:int) pow 3 - &3 * a * b pow 2 = x pow 2` THEN
      CONV_TAC INT_RING;
      UNDISCH_TAC `&3 * (a:int) pow 2 * b - b pow 3 = y pow 2` THEN
      CONV_TAC INT_RING]]);;

prioritize_real();;
prioritize_num();;
