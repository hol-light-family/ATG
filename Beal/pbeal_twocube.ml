(* ========================================================================= *)
(* Two cubes: the Eisenstein factor of x^3 + y^3 = z^n is an n-th power.     *)
(*                                                                           *)
(* For coprime integers x, y, an integer z > 0 and an exponent n not         *)
(* divisible by 3 with x^3 + y^3 = z^n, the Eisenstein integer               *)
(* bt = zeta x + zeta^2 y (of norm x^2 - x y + y^2) is rho^e b^n, or the     *)
(* negative of that when n is even, where e = 1 if 3 divides x + y (which    *)
(* happens exactly when 3 divides z) and e = 0 otherwise, b is coprime to    *)
(* its conjugate and its norm m is coprime to 3 and to x + y; moreover       *)
(* x + y = 3^(e (n - 1)) s^n, x^2 - x y + y^2 = 3^e m^n, z = 3^e s m with    *)
(* s, m > 0 (PBEAL_TWOCUBE_SPLIT). This is the root extraction of Lemma 2.2  *)
(* and of the equation at the end of Section 2.2 of the paper.               *)
(*                                                                           *)
(* The steps: PBEAL_TWOCUBE_PAIR (zeta x + zeta^2 y = rho^e al with the norm *)
(* of al coprime to 3 and to x + y), PBEAL_TWOCUBE_UNIT_ABSORB and           *)
(* PBEAL_TWOCUBE_ABSORB (units are n-th powers up to sign when 3 does not    *)
(* divide n), PBEAL_TWOCUBE_PAIR_COPRIME (al is coprime to its conjugate),   *)
(* PBEAL_TWOCUBE_SPLIT_ELEM (the root extraction for al),                    *)
(* PBEAL_TWOCUBE_THREE_Z and PBEAL_TWOCUBE_SPLIT_REST (the integer side),    *)
(* PBEAL_TWOCUBE_SPLIT.                                                      *)
(*                                                                           *)
(* Here the Eisenstein integers are imag_quadratic_integers 3 (as in         *)
(* Baker/flt3.ml), the norm of b is the integer m with real_of_int m = norm  *)
(* b pow 2, zeta is pbeal_zeta, sqrt(-3) is pbeal_rho, and the conjugate is  *)
(* cnj. The norm of an element is carried as an integer variable with a      *)
(* hypothesis, not as a function; coprimality in the ring is ring_coprime,   *)
(* used through its Bezout form (PBEAL_EIS_COPRIME of                        *)
(* Beal/pbeal_eisenstein.ml), and the power extraction is                    *)
(* UFD_COPRIME_MUL_POW of ANT/ufd.ml (PBEAL_EIS_COPRIME_MUL_POW); the        *)
(* integer facts on the prime 3 (PBEAL_TWOCUBE_COPRIME_3,                    *)
(* PBEAL_TWOCUBE_3_DIVIDES_POW) are INT_PRIME_COPRIME_EQ and                 *)
(* INT_PRIME_DIVPOW of Library/integer.ml at the prime 3.                    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer lemmas: the prime 3, divisibility of powers, squares modulo 3.    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_COPRIME_3 = prove
 (`!n:int. ~(&3 divides n) ==> coprime(n,&3)`,
  MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; PRIME_CONV `prime 3`;
            INT_COPRIME_SYM]);;

let PBEAL_TWOCUBE_3_DIVIDES_POW = prove
 (`!(k:int) (n:num). &3 divides k pow n ==> &3 divides k`,
  MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME; PRIME_CONV `prime 3`]);;

let PBEAL_TWOCUBE_INT_DIVIDES_POW_REV = prove
 (`!(n:num) (a:int) (b:int).
        ~(n = 0) /\ a pow n divides b pow n ==> a divides b`,
  MESON_TAC[INT_DIVIDES_POW2_REV]);;

let PBEAL_TWOCUBE_SQUARE_MOD3 = prove
 (`!n. ~(3 divides n) ==> ?k. n * n = 3 * k + 1`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `q = n DIV 3` THEN ABBREV_TAC `r = n MOD 3` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `r = 1 \/ r = 2` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `r < 3 /\ ~(r = 0) ==> r = 1 \/ r = 2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(3 divides n)` THEN
    UNDISCH_TAC `n = q * 3 + r` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    EXISTS_TAC `3 * q * q + 2 * q` THEN
    ASM_SMT_TAC[];
    EXISTS_TAC `3 * q * q + 4 * q + 1` THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pair: zeta x + zeta^2 y = rho^e al with the norm of al coprime to     *)
(* 3 and to x + y.                                                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_PAIR = prove
 (`!(x:int) (y:int).
        coprime(x,y)
        ==> ?(e:num) (al:complex) (m0:int).
               e <= 1 /\ (e = 1 <=> &3 divides (x + y)) /\
               al IN ring_carrier(imag_quadratic_integers 3) /\
               real_of_int m0 = norm al pow 2 /\
               pbeal_zeta * Cx(real_of_int x) +
               pbeal_zeta pow 2 * Cx(real_of_int y) = pbeal_rho pow e * al /\
               x pow 2 - x * y + y pow 2 = &3 pow e * m0 /\
               coprime(m0,x + y) /\ coprime(m0,&3)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(&3:int) divides (x + y)` THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `k:int` o GEN_REWRITE_RULE I [int_divides]) THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `Cx(real_of_int(&2 * k - y)) + Cx(real_of_int k) * pbeal_zeta`;
      `(&2 * k - y) pow 2 - (&2 * k - y) * (k:int) + k pow 2`] THEN
    ASM_REWRITE_TAC[LE_REFL; PBEAL_EIS_NORM_ZETA_INT] THEN
    SUBGOAL_THEN
     `coprime((&2 * k - y) pow 2 - (&2 * k - y) * (k:int) + k pow 2,&3 * k)`
    ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`x + y:int = &3 * k`; `coprime(x:int,y)`] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [PBEAL_EIS_CARRIER_TAC;
      SUBGOAL_THEN `x:int = &3 * k - y` SUBST1_TAC THENL
       [UNDISCH_TAC `x + y:int = &3 * k` THEN INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_1; int_sub_th; int_mul_th; int_of_num_th;
                  CX_SUB; CX_MUL; PBEAL_EIS_RHO_ZETA_ALT] THEN
      MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[INT_POW_1] THEN UNDISCH_TAC `x + y:int = &3 * k` THEN
      CONV_TAC INT_RING;
      FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP (INTEGER_RULE
       `!a b c:int. coprime(a,b * c) ==> coprime(a,b)`))];
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PBEAL_TWOCUBE_COPRIME_3) THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `Cx(real_of_int(--y)) + Cx(real_of_int(x - y)) * pbeal_zeta`;
      `(--y) pow 2 - (--y) * (x - y) + ((x:int) - y) pow 2`] THEN
    ASM_REWRITE_TAC[ARITH; PBEAL_EIS_NORM_ZETA_INT] THEN
    SUBGOAL_THEN
     `(--y) pow 2 - (--y) * (x - y) + ((x:int) - y) pow 2 =
      (x + y) pow 2 - &3 * x * y`
    SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [PBEAL_EIS_CARRIER_TAC;
      REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; int_sub_th; int_neg_th;
                  CX_SUB; CX_NEG] THEN
      MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[INT_POW; INT_MUL_LID] THEN CONV_TAC INT_RING;
      MATCH_MP_TAC(INTEGER_RULE
       `!x y t:int. coprime(x,y) /\ coprime(x + y,t)
                    ==> coprime((x + y) pow 2 - t * x * y,x + y)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(INTEGER_RULE
       `!x y t:int. coprime(x + y,t)
                    ==> coprime((x + y) pow 2 - t * x * y,t)`) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Units are n-th powers up to sign when 3 does not divide n; al is coprime  *)
(* to its conjugate.                                                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_UNIT_ABSORB = prove
 (`!u n. ring_unit (imag_quadratic_integers 3) u /\ ~(3 divides n)
         ==> ?v. ring_unit (imag_quadratic_integers 3) v /\
                 (u = v pow n \/ u = --(v pow n))`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `(u:complex) pow n` THEN
  ASM_SIMP_TAC[FLT3_UNIT_POW] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o
    MATCH_MP PBEAL_TWOCUBE_SQUARE_MOD3) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_POW; COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  ASM_SMT_TAC[COMPLEX_POW_POW; PBEAL_EIS_UNIT_CUBE; COMPLEX_POW_ONE;
    COMPLEX_MUL_LID; COMPLEX_POW_NEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG]);;

let PBEAL_TWOCUBE_ABSORB = prove
 (`!u g n. ring_unit (imag_quadratic_integers 3) u /\
           g IN ring_carrier(imag_quadratic_integers 3) /\
           ~(3 divides n)
           ==> ?b. b IN ring_carrier(imag_quadratic_integers 3) /\
                   (u * g pow n = b pow n \/
                    ~ODD n /\ u * g pow n = --(b pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_TWOCUBE_UNIT_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PBEAL_EIS_UNIT_IN) THEN
  STRIP_TAC THENL
   [EXISTS_TAC `v * g:complex` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_MUL] THEN PBEAL_EIS_CARRIER_TAC;
    ASM_CASES_TAC `ODD n` THENL
     [EXISTS_TAC `--(v * g):complex` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_NEG; GSYM NOT_ODD; COMPLEX_POW_MUL;
                      COMPLEX_MUL_LNEG] THEN
      PBEAL_EIS_CARRIER_TAC;
      EXISTS_TAC `v * g:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LNEG] THEN
      PBEAL_EIS_CARRIER_TAC]]);;

let PBEAL_TWOCUBE_PAIR_COPRIME = prove
 (`!(x:int) (y:int) d al (m0:int).
        al IN ring_carrier(imag_quadratic_integers 3) /\
        d IN ring_carrier(imag_quadratic_integers 3) /\
        real_of_int m0 = norm al pow 2 /\
        coprime(m0,x + y) /\
        pbeal_zeta * Cx(real_of_int x) +
        pbeal_zeta pow 2 * Cx(real_of_int y) = d * al
        ==> ring_coprime (imag_quadratic_integers 3) (al,cnj al)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`al:complex`; `m0:int`; `x + y:int`]
    PBEAL_EIS_COPRIME_NORM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[PBEAL_EIS_COPRIME] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:complex` (X_CHOOSE_THEN `t:complex`
    STRIP_ASSUME_TAC) o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[PBEAL_EIS_CNJ_IN] THEN
  MAP_EVERY EXISTS_TAC [`s - t * d:complex`; `--(t * cnj d)`] THEN
  REPEAT(CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
  UNDISCH_TAC
   `pbeal_zeta * Cx(real_of_int x) +
    pbeal_zeta pow 2 * Cx(real_of_int y) = d * al` THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `cnj` th)) THEN
  UNDISCH_TAC `s * al + t * Cx(real_of_int(x + y)) = Cx(&1)` THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX; PBEAL_EIS_ZETA_CNJ;
              int_add_th; CX_ADD] THEN
  MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The root extraction for al.                                               *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_DIVIDES_POW = prove
 (`!b n. b IN ring_carrier(imag_quadratic_integers 3) /\ ~(n = 0)
         ==> ring_divides (imag_quadratic_integers 3) b (b pow n) /\
             ring_divides (imag_quadratic_integers 3) b (--(b pow n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[PBEAL_EIS_DIVIDES; complex_pow; PBEAL_EIS_CLOSED] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(b:complex) pow j`; EXISTS_TAC `--((b:complex) pow j)`] THEN
  ASM_SIMP_TAC[PBEAL_EIS_CLOSED] THEN CONV_TAC COMPLEX_RING);;

let PBEAL_TWOCUBE_SPLIT_ELEM = prove
 (`!al (m0:int) (t:int) (z:int) n.
        al IN ring_carrier(imag_quadratic_integers 3) /\
        real_of_int m0 = norm al pow 2 /\
        ring_coprime (imag_quadratic_integers 3) (al,cnj al) /\
        coprime(m0,t) /\ ~(3 divides n) /\ m0 * t = z pow n
        ==> ?b. b IN ring_carrier(imag_quadratic_integers 3) /\
                (al = b pow n \/ ~ODD n /\ al = --(b pow n)) /\
                ring_coprime (imag_quadratic_integers 3) (b,cnj b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`al:complex`; `cnj al * Cx(real_of_int t)`;
                `Cx(real_of_int z)`; `n:num`] PBEAL_EIS_COPRIME_MUL_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FLT3_INT_IN] THEN REPEAT CONJ_TAC THENL
     [PBEAL_EIS_CARRIER_TAC;
      ASM_SMT_TAC[PBEAL_EIS_COPRIME_RMUL; PBEAL_EIS_COPRIME_NORM];
      ASM_SMT_TAC[COMPLEX_MUL_ASSOC; PBEAL_EIS_MUL_CNJ; CX_MUL; CX_POW]];
    ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_TWOCUBE_ABSORB; PBEAL_TWOCUBE_DIVIDES_POW;
    PBEAL_EIS_COPRIME_DIVISORS; PBEAL_EIS_DIVIDES_CNJ; DIVIDES_0]);;

(* ------------------------------------------------------------------------- *)
(* The integer side.                                                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_THREE_Z = prove
 (`!(x:int) (y:int) (z:int) n.
        ~(n = 0) /\ x pow 3 + y pow 3 = z pow n
        ==> (&3 divides (x + y) <=> &3 divides z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC PBEAL_TWOCUBE_3_DIVIDES_POW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP (INTEGER_RULE
     `!d x y:int. d divides (x + y) ==> d divides (x pow 3 + y pow 3)`));
    MATCH_MP_TAC PBEAL_TWOCUBE_3_DIVIDES_POW THEN EXISTS_TAC `3` THEN
    SUBGOAL_THEN
     `((x:int) + y) pow 3 = z pow n + &3 * (x * y * (x + y))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING; ALL_TAC] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!d a b:int. d divides a ==> d divides (a + d * b)`) THEN
    ASM_SIMP_TAC[INT_DIVIDES_RPOW]]);;

let PBEAL_TWOCUBE_SPLIT_REST = prove
 (`!(s0:int) (z:int) (w:int) e n.
        ~(n = 0) /\ &0 < z /\ &0 <= w /\ e <= 1 /\
        w pow n * (&3 pow e * s0) = z pow n
        ==> &0 < w /\
            ?s. &0 < s /\ z = &3 pow e * s * w /\
                s0 = &3 pow (e * (n - 1)) * s pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `w:int`; `z:int`]
    PBEAL_TWOCUBE_INT_DIVIDES_POW_REV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[int_divides];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `&0:int < w` ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `&0:int <= w /\ ~(w = &0) ==> &0 < w`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < k` ASSUME_TAC THENL
   [UNDISCH_TAC `&0:int < w * k` THEN ASM_SIMP_TAC[INT_LT_MUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 pow e * s0:int = k pow n` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW_MUL; INT_EQ_MUL_LCANCEL; INT_POW_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
   `e <= 1 ==> e = 0 \/ e = 1`))
  THENL
   [EXISTS_TAC `k:int` THEN
    UNDISCH_TAC `&3 pow 0 * s0:int = k pow SUC j` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; INT_POW; INT_MUL_LID] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    SUBGOAL_THEN `(&3:int) divides k` MP_TAC THENL
     [MATCH_MP_TAC PBEAL_TWOCUBE_3_DIVIDES_POW THEN EXISTS_TAC `SUC j` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_POW_1] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int` SUBST_ALL_TAC) THEN
    EXISTS_TAC `s:int` THEN
    REWRITE_TAC[MULT_CLAUSES; INT_POW_1] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0:int < &3 * s` THEN INT_ARITH_TAC;
      CONV_TAC INT_RING;
      UNDISCH_TAC `&3 pow 1 * s0:int = (&3 * s) pow SUC j` THEN
      REWRITE_TAC[INT_POW_1; INT_POW; INT_POW_MUL] THEN
      CONV_TAC INT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The split.                                                                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_TWOCUBE_SPLIT = prove
 (`!(x:int) (y:int) (z:int) (n:num).
        ~(3 divides n) /\ coprime(x,y) /\ &0 < z /\
        x pow 3 + y pow 3 = z pow n
        ==> ?(e:num) (s:int) (m:int) (b:complex).
               e <= 1 /\
               (e = 1 <=> &3 divides (x + y)) /\
               (e = 1 <=> &3 divides z) /\
               x + y = &3 pow (e * (n - 1)) * s pow n /\
               x pow 2 - x * y + y pow 2 = &3 pow e * m pow n /\
               z = &3 pow e * s * m /\
               &0 < s /\ &0 < m /\
               b IN ring_carrier(imag_quadratic_integers 3) /\
               real_of_int m = norm b pow 2 /\
               ring_coprime (imag_quadratic_integers 3) (b,cnj b) /\
               coprime(m,&3) /\ coprime(m,x + y) /\
               (pbeal_zeta * Cx(real_of_int x) +
                pbeal_zeta pow 2 * Cx(real_of_int y) =
                pbeal_rho pow e * b pow n \/
                ~ODD n /\
                pbeal_zeta * Cx(real_of_int x) +
                pbeal_zeta pow 2 * Cx(real_of_int y) =
                --(pbeal_rho pow e * b pow n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PBEAL_TWOCUBE_PAIR) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `al:complex`
   (X_CHOOSE_THEN `m0:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `m0 * (&3 pow e * (x + y)):int = z pow n` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:int) pow 3 + y pow 3 = z pow n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(x:int) pow 2 - x * y + y pow 2 = &3 pow e * m0` THEN
    SPEC_TAC(`(&3:int) pow e`,`t:int`) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `pbeal_rho pow e`; `al:complex`; `m0:int`]
    PBEAL_TWOCUBE_PAIR_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN PBEAL_EIS_CARRIER_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`al:complex`; `m0:int`; `&3 pow e * (x + y):int`; `z:int`;
                `n:num`] PBEAL_TWOCUBE_SPLIT_ELEM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_COPRIME_RMUL; INT_COPRIME_RPOW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(MATCH_MP PBEAL_EIS_NORM_INT
   (ASSUME `b IN ring_carrier(imag_quadratic_integers 3)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `m0:int = m pow n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th] THEN ASM_SMT_TAC[NORM_NEG;
     COMPLEX_NORM_POW; REAL_POW_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_TWOCUBE_THREE_Z; INT_COPRIME_LPOW;
    PBEAL_TWOCUBE_SPLIT_REST; COMPLEX_MUL_RNEG; DIVIDES_0]);;
