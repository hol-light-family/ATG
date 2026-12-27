(* ========================================================================= *)
(* Two cubes and a fourth power: x^3 + y^3 = z^4 has no solution in nonzero  *)
(* integers with x and y coprime (PBEAL_CUBES_FOURTH). The paper cites Bruin *)
(* for this signature; here the case where 3 divides z is settled by the     *)
(* descent of Beal/pbeal_descent334.ml.                                      *)
(*                                                                           *)
(* Proof. One may take z > 0. By PBEAL_TWOCUBE_SPLIT with n = 4 there are    *)
(* e <= 1, s > 0, m > 0 and an Eisenstein integer b of norm m with           *)
(* x + y = 3^(3 e) s^4, x^2 - x y + y^2 = 3^e m^4 and                        *)
(* zeta x + zeta^2 y = +- rho^e b^4.                                         *)
(* Case e = 0 (3 does not divide z; PBEAL_CUBES_FOURTH_FIRST): the trace of  *)
(* zeta x + zeta^2 y is -(x + y) = -s^4, and for a = b + cnj b the trace of  *)
(* b^4 is 2 (a^2 - m)^2 - a^4 with a^2 - m divisible by 3                    *)
(* (PBEAL_CUBES_FOURTH_TRACE). With the sign + this is                       *)
(* a^4 = s^4 + 2 (a^2 - m)^2, so a^2 = m by Fermat's theorem on              *)
(* x^4 + y^4 = z^2 (PBEAL_CUBES_FOURTH_FERMAT_TWO from FERMAT_QUARTIC_INT),  *)
(* hence m^2 = a^4 = s^4 = x + y and x^2 - x y + y^2 = m^4 = (x + y)^2, that *)
(* is x y = 0. With the sign - it is s^4 + a^4 = 2 (a^2 - m)^2, which is     *)
(* divisible by 3, so 3 divides s^4 = x + y (fourth powers are 0 or 1        *)
(* modulo 3), against e = 0.                                                 *)
(* Case e = 1 (3 divides z): x + y = 27 s^4 and x^2 - x y + y^2 = 3 m^4 give *)
(* (x - y)^2 + 243 s^8 = 4 m^4 with m coprime to 243 s^8, which              *)
(* PBEAL_D334_NO_SECOND excludes (PBEAL_CUBES_FOURTH_POS).                   *)
(*                                                                           *)
(* Main result: PBEAL_CUBES_FOURTH.                                          *)
(*                                                                           *)
(* Encoding: the trace of an Eisenstein integer b is the complex trace       *)
(* b + cnj b, an integer by PBEAL_EIS_COORDS_ZETA of                         *)
(* Beal/pbeal_eisenstein.ml. PBEAL_CUBES_FOURTH is stated for z nonzero: the *)
(* reduction to z > 0 (by z^4 = (-z)^4) is part of its proof.                *)
(* Priority: int (the statement has all its variables annotated).            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_twocube.ml";;
needs "Beal/pbeal_descent334.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* r^4 = s^4 + 2 v^2 with s nonzero forces v = 0, because                    *)
(* (r s)^4 + v^4 = (s^4 + v^2)^2.                                            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_CUBES_FOURTH_FERMAT_TWO = prove
 (`!(r:int) (s:int) (v:int).
        ~(s = &0) /\ r pow 4 = s pow 4 + &2 * v pow 2 ==> v = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r * s:int`; `v:int`; `(s:int) pow 4 + v pow 2`]
    FERMAT_QUARTIC_INT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `r pow 4 = s pow 4 + &2 * v pow 2` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
  ASM_SMT_TAC[INT_LE_POW_2; INT_POW_EQ_0; INT_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* The trace of the fourth power of an Eisenstein integer b of norm m and    *)
(* trace a is 2 (a^2 - m)^2 - a^4, and 3 divides a^2 - m.                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_CUBES_FOURTH_TRACE = prove
 (`!(b:complex) (m:int).
        b IN ring_carrier(imag_quadratic_integers 3) /\
        real_of_int m = norm b pow 2
        ==> ?(a:int) (c:int).
               a pow 2 - m = &3 * c /\
               b pow 4 + cnj b pow 4 =
               Cx(real_of_int(&2 * (a pow 2 - m) pow 2 - a pow 4))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP PBEAL_EIS_COORDS_ZETA) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `m:int = u pow 2 - u * v + v pow 2` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[int_eq]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 * u - v:int`; `u pow 2 - u * v:int`] THEN
  CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `b pow 4 + cnj b pow 4 =
    Cx(&2) * ((b + cnj b) pow 2 - b * cnj b) pow 2 - (b + cnj b) pow 4`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_EIS_MUL_CNJ; int_sub_th; int_mul_th;
    int_pow_th; int_of_num_th; CX_SUB; CX_MUL; CX_POW]);;

(* ------------------------------------------------------------------------- *)
(* The case where 3 does not divide x + y.                                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_CUBES_FOURTH_FIRST = prove
 (`!(x:int) (y:int) (s:int) (m:int) (b:complex).
        ~(x = &0) /\ ~(y = &0) /\ ~(&3 divides (x + y)) /\
        x + y = s pow 4 /\ x pow 2 - x * y + y pow 2 = m pow 4 /\
        b IN ring_carrier(imag_quadratic_integers 3) /\
        real_of_int m = norm b pow 2 /\
        (pbeal_zeta * Cx(real_of_int x) +
         pbeal_zeta pow 2 * Cx(real_of_int y) = b pow 4 \/
         pbeal_zeta * Cx(real_of_int x) +
         pbeal_zeta pow 2 * Cx(real_of_int y) = --(b pow 4))
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL PBEAL_CUBES_FOURTH_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `c:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`real_of_int x`; `real_of_int y`]
    PBEAL_EIS_TWOCUBE_TRACE) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[CNJ_NEG; CNJ_POW; GSYM COMPLEX_NEG_ADD] THEN
  REWRITE_TAC[GSYM CX_NEG; CX_INJ; GSYM int_add_th; GSYM int_neg_th;
              GSYM int_eq] THEN
  DISCH_TAC THENL
   [MP_TAC(SPECL [`a:int`; `s:int`; `&3 * c:int`]
      PBEAL_CUBES_FOURTH_FERMAT_TWO) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[INT_DIVIDES_0];
      DISCH_TAC] THEN
    SUBGOAL_THEN `x * y = &0` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&3 * c = &0`; `a pow 2 - m = &3 * c`;
        `&2 * (&3 * c) pow 2 - a pow 4 = --(x + y)`;
        `x pow 2 - x * y + y pow 2 = m pow 4`] THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[INT_ENTIRE]];
    SUBGOAL_THEN `&3 divides (s pow 4 + a pow 4)` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&6 * c pow 2` THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(&3 divides (x + y))` THEN
    ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    PURE_ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
    MP_TAC(SPEC `(a:int) pow 2` PBEAL_D334_SQUARE_MOD3) THEN
    MP_TAC(SPEC `(s:int) pow 2` PBEAL_D334_SQUARE_MOD3) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for z > 0, by the two cases of PBEAL_TWOCUBE_SPLIT.           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_CUBES_FOURTH_POS = prove
 (`!(x:int) (y:int) (z:int).
        ~(x = &0) /\ ~(y = &0) /\ coprime(x,y) /\ &0 < z
        ==> ~(x pow 3 + y pow 3 = z pow 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `z:int`; `4`] PBEAL_TWOCUBE_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[num_divides; GSYM INT_REM_EQ_0] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `s:int`
   (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `b:complex`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBGOAL_THEN `e = 0 \/ e = 1` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `e <= 1` THEN ARITH_TAC;
    ASM_SMT_TAC[complex_pow;
      COMPLEX_MUL_LID; PBEAL_CUBES_FOURTH_FIRST];
    RULE_ASSUM_TAC(CONV_RULE(NUM_REDUCE_CONV THENC INT_REDUCE_CONV)) THEN
    MATCH_MP_TAC PBEAL_D334_NO_SECOND THEN
    MAP_EVERY EXISTS_TAC [`m:int`; `s:int`; `x - y:int`] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < s` THEN INT_ARITH_TAC;
      MATCH_MP_TAC(INTEGER_RULE
       `!m a n c:int. coprime(m,a) /\ a pow 2 = n * c ==> coprime(m,n)`) THEN
      MAP_EVERY EXISTS_TAC [`x + y:int`; `&3:int`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `x + y = &27 * s pow 4` THEN CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC
       [`x pow 2 - x * y + y pow 2 = &3 * m pow 4`;
        `x + y = &27 * s pow 4`] THEN
      CONV_TAC INT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The main result: z nonzero, by z^4 = (-z)^4.                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_CUBES_FOURTH = prove
 (`!(x:int) (y:int) (z:int).
        ~(x = &0) /\ ~(y = &0) /\ ~(z = &0) /\ coprime(x,y)
        ==> ~(x pow 3 + y pow 3 = z pow 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < z \/ &0 < --z` DISJ_CASES_TAC THENL
   [UNDISCH_TAC `~(z = &0)` THEN INT_ARITH_TAC;
    MATCH_MP_TAC PBEAL_CUBES_FOURTH_POS THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`x:int`; `y:int`; `--z:int`] PBEAL_CUBES_FOURTH_POS) THEN
    ASM_REWRITE_TAC[INT_POW_NEG; ARITH_EVEN]]);;
