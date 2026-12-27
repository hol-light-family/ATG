(* ========================================================================= *)
(* The twisted theta series of Tunnell's ternary form at the cusps 0 and     *)
(* 1/2: expansions of the transforms z -> -1/z and z -> -1/z + 1/2.          *)
(*                                                                           *)
(* Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2. For squarefree d = 1 (mod 8) and a base  *)
(* vector w that is a cone vector at every prime of d, tunnell_series d w    *)
(* and tunnell_count_series d w (Congruent/tunnelltheta.ml) are the series   *)
(* with the coefficients tunnell_twisted_sum d w m and                       *)
(* tunnell_twisted_count d w m at exp(2 pi i m z / 8), m = 1 (mod 8). With   *)
(* the principal square root, for z in the upper half-plane:                 *)
(*                                                                           *)
(*   TUNNELL_SERIES_S: tunnell_series d w (-1/z) / sqrt(-i z)^3 is the sum   *)
(*     of a series b(k) exp(2 pi i (4 k + 1) z / 16), k >= 0.                *)
(*   TUNNELL_COUNT_SERIES_S: tunnell_count_series d w (-1/z) / sqrt(-i z)^3  *)
(*     is the sum of a series b(k) exp(2 pi i k z / 4), k >= 0, and          *)
(*     b(0) = 0 if d > 1.                                                    *)
(*   TUNNELL_SERIES_HALF_S: tunnell_series d w (-1/z + 1/2) / sqrt(-i z)^3   *)
(*     is the sum of a series c(k) exp(2 pi i (8 k + 3) z / 32).             *)
(*   TUNNELL_COUNT_SERIES_HALF_S: tunnell_count_series d w (-1/z + 1/2) /    *)
(*     sqrt(-i z)^3 is the sum of a series c(k) exp(2 pi i (8 k + 5) z /     *)
(*     32).                                                                  *)
(*   TUNNELL_BASE_LEADING: for d = 1 (and the base vector (0,1,0)) the       *)
(*     coefficient of index 0 is not 0 in each of the four expansions.       *)
(*                                                                           *)
(* The coefficients do not depend on z. So the two series, which have the    *)
(* exponents in 1/8 + Z at the cusp oo, have the exponents in 1/16 + Z/4     *)
(* and Z/4 at the cusp 0 and in 3/32 + Z/4 and 5/32 + Z/4 at the cusp 1/2;   *)
(* this is what the comparison of tunnell_series d w with tunnell_series 1 w *)
(* on the modular curve of level 4 uses.                                     *)
(*                                                                           *)
(* Method. With the weight W = tunnell_weight j d w of                       *)
(* Congruent/tunnellfourier.ml (j = 1 for the twisted sums, j = 0 for the    *)
(* counts), the series is the theta series of W:                             *)
(*   F(z) = ternary_theta W (2 z / (8 d)) (z / (8 d)) (8 z / (8 d))          *)
(* (TCU_SERIES_THETA, from TUNNELL_SERIES_SUMS). Poisson summation           *)
(* (TERNARY_THETA_INVERSION) with a modulus N divisible by the period gives  *)
(*   F(-1/z) = sqrt(-i z)^3 K * the sum over all (s,t,u) of                  *)
(*       What(s,t,u) exp(2 pi i (4 s^2 + 8 t^2 + u^2) d z / (4 N^2)),        *)
(* K a positive constant and What = ternary_fourier N W (TCU_THETA_CUSP),    *)
(* and the terms are grouped by the value of 4 s^2 + 8 t^2 + u^2             *)
(* (TCU_CUSP_SERIES). What vanishes unless d divides 4 s^2 + 8 t^2 + u^2     *)
(* (TCU_WEIGHT_FOURIER_SUPPORT). At the cusp 0, N = 2 d: the weight changes  *)
(* by the factor (-1)^j under z -> z + d, so u = j (mod 2)                   *)
(* (TCU_FOURIER_PARITY_S) and the value of the form is d (4 i + j). At the   *)
(* cusp 1/2 the shift by 1/2 multiplies the weight by                        *)
(* exp(2 pi i Q0(v) / (16 d)), which on the support of the weight is         *)
(* tunnell_half_twist d v = exp(2 pi i d Q0(v) / 16) (TCU_THETA_HALF), a     *)
(* factor of period 8; N = 8 d, and the new weight                           *)
(* changes by -1, -1, (-1)^(j + 1) under x -> x + 2 d, y -> y + 4 d,         *)
(* z -> z + d (TCU_WEIGHT_HALF_SHIFT), so s = 2 (mod 4), t is odd and        *)
(* u = 0 or 4 (mod 8) for j = 1 or 0 (TCU_FOURIER_PARITY_HALF), and the      *)
(* value of the form is 8 d (8 i + 3) or 8 d (8 i + 5). For d = 1 the        *)
(* weights are products of functions of one variable, the transform is the   *)
(* product of three sums over the residues modulo 2 or 8, and its values at  *)
(* the vectors of the lowest level are computed (TCU_BASE_VALUES): 2, 2 at   *)
(* the cusp 0 and 64 (r^3 + r^15), r = exp(2 pi i / 16), at the cusp 1/2.    *)
(*                                                                           *)
(* Sources: J. B. Tunnell, A classical Diophantine problem and modular forms *)
(* of weight 3/2 (Inventiones mathematicae 72, 1983); G. Shimura, On modular *)
(* forms of half integral weight (Annals of Mathematics 97, 1973), section   *)
(* 2; N. Koblitz, Introduction to Elliptic Curves and Modular Forms,         *)
(* chapter IV.                                                               *)
(* ========================================================================= *)

needs "Congruent/tunnellfourier.ml";;
needs "Congruent/tunnelltheta.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The two series are the theta series of the weights: the terms of the      *)
(* theta series are grouped by the norm d (8 k + 1).                         *)
(* ------------------------------------------------------------------------- *)

let TCU_CONG_1_8 = prove
 (`!d. (d == 1) (mod 8) ==> ODD d /\ ~(d = 0)`,
  SIMP_TAC[TTH_CONG_NZ]);;

let TCU_SERIES_WEIGHT = prove
 (`!j d w z.
        squarefree d /\ (d == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\ &0 < Im z
        ==> ((\k. Cx(real_of_int
                     (isum {v | tunnell_q0 v = &(d * (8 * k + 1))}
                           (\v. cone_character d v w *
                                tunnell_sign v pow j))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + 1) / &8) * z))
             sums ternary_theta (tunnell_weight j d w)
                    (Cx(&2) * z / Cx(&(8 * d))) (Cx(&1) * z / Cx(&(8 * d)))
                    (Cx(&8) * z / Cx(&(8 * d)))) (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TCU_CONG_1_8) THEN
  MP_TAC(ISPECL
   [`2`; `1`; `8`; `tunnell_weight j d w`; `\i. d * (8 * i + 1)`;
    `z / Cx(&(8 * d))`] TERNARY_THETA_SERIES) THEN
  REWRITE_TAC[ARITH_EQ; INT_MUL_LID; GSYM tunnell_q0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TCU_PERIODIC_BOUNDED THEN EXISTS_TAC `2 * d` THEN
      ASM_SIMP_TAC[ETA_AX; TCU_WEIGHT_PERIODIC; MULT_EQ_0; ARITH_EQ];
      ASM_SMT_TAC[IM_DIV_CX; REAL_LT_DIV];
      ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TCU_WEIGHT_SUPPORT]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN BINOP_TAC THENL
   [SUBGOAL_THEN
     `{(x:int,y:int,t:int) | tunnell_q0 (x,y,t) = &(d * (8 * k + 1))} =
      {v | tunnell_q0 v = &(d * (8 * k + 1))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TCU_IN_TRIPLE; IN_ELIM_THM];
      ALL_TAC] THEN
    SIMP_TAC[TCU_CX_ISUM; TUNNELL_VECTORS_FINITE] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TCU_WEIGHT_LEVEL THEN
    EXISTS_TAC `8 * k + 1` THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`8`,`n:num`) THEN CONV_TAC NUMBER_RULE;
    AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]]);;

let TCU_SERIES_THETA = prove
 (`!d w z.
        squarefree d /\ (d == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\ &0 < Im z
        ==> tunnell_series d w z =
            ternary_theta (tunnell_weight 1 d w)
              (Cx(&2) * z / Cx(&(8 * d))) (Cx(&1) * z / Cx(&(8 * d)))
              (Cx(&8) * z / Cx(&(8 * d))) /\
            tunnell_count_series d w z =
            ternary_theta (tunnell_weight 0 d w)
              (Cx(&2) * z / Cx(&(8 * d))) (Cx(&1) * z / Cx(&(8 * d)))
              (Cx(&8) * z / Cx(&(8 * d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_SERIES_SUMS) THEN
  ASM_REWRITE_TAC[tunnell_twisted_sum; tunnell_twisted_count] THEN
  MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SERIES_UNIQUE) THENL
   [MP_TAC(SPECL [`1`; `d:num`; `w:int#int#int`; `z:complex`]
      TCU_SERIES_WEIGHT);
    MP_TAC(SPECL [`0`; `d:num`; `w:int#int#int`; `z:complex`]
      TCU_SERIES_WEIGHT)] THEN
  ASM_REWRITE_TAC[INT_POW_1; INT_POW; INT_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The transform at the cusp 0 of the theta series of a periodic weight      *)
(* with respect to the form Q0 / (8 d): Poisson summation with the           *)
(* arguments -1/(4 w), w = d z, 2 d z, d z / 4, and the series of the        *)
(* transformed theta series by the values of 4 s^2 + 8 t^2 + u^2.            *)
(* ------------------------------------------------------------------------- *)

let TCU_THETA_CUSP = prove
 (`!d N c z.
        ~(d = 0) /\ ~(N = 0) /\ ternary_periodic N c /\ &0 < Im z
        ==> ternary_theta c (Cx(&2) * --inv z / Cx(&(8 * d)))
                            (Cx(&1) * --inv z / Cx(&(8 * d)))
                            (Cx(&8) * --inv z / Cx(&(8 * d))) /
            csqrt(--ii * z) pow 3 =
            Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
            Cx(&N) pow 3 *
            ternary_theta (ternary_fourier N c)
              (Cx(&4) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2))
              (Cx(&8) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2))
              (Cx(&1) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(z = Cx(&0)) /\ ~(Cx(&d) = Cx(&0)) /\ ~(Cx(&N) = Cx(&0)) /\ &0 < &d`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_INJ; IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * --inv z / Cx(&(8 * d)) = --inv(Cx(&4) * Cx(&d) * z) /\
    Cx(&1) * --inv z / Cx(&(8 * d)) = --inv(Cx(&4) * Cx(&2 * &d) * z) /\
    Cx(&8) * --inv z / Cx(&(8 * d)) = --inv(Cx(&4) * Cx(&d / &4) * z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; CX_DIV] THEN
    MAP_EVERY UNDISCH_TAC [`~(z = Cx(&0))`; `~(Cx(&d) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `c:int#int#int->complex`; `Cx(&d) * z`; `Cx(&2 * &d) * z`;
    `Cx(&d / &4) * z`] TERNARY_THETA_INVERSION) THEN
  ASM_REWRITE_TAC[IM_MUL_CX] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `--(Cx(&2) * ii * Cx(&d) * z) = Cx(&2 * &d) * --ii * z /\
    --(Cx(&2) * ii * Cx(&2 * &d) * z) = Cx(&4 * &d) * --ii * z /\
    --(Cx(&2) * ii * Cx(&d / &4) * z) = Cx(&d / &2) * --ii * z`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &d /\ &0 < &4 * &d /\ &0 < &d / &2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TCU_CSQRT_MUL_LCX] THEN
  SUBGOAL_THEN
   `(Cx(&d) * z) / Cx(&N) pow 2 =
    Cx(&4) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2) /\
    (Cx(&2 * &d) * z) / Cx(&N) pow 2 =
    Cx(&8) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2) /\
    (Cx(&d / &4) * z) / Cx(&N) pow 2 =
    Cx(&1) * Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(csqrt(--ii * z) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CSQRT_EQ_0; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ];
    REWRITE_TAC[CX_MUL] THEN UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

let TCU_CUSP_SERIES = prove
 (`!d N c n z.
        ~(d = 0) /\ ~(N = 0) /\ ternary_periodic N c /\
        (!i j. n i = n j ==> i = j) /\
        (!s t u. ~(ternary_fourier N c (s,t,u) = Cx(&0))
                 ==> ?i. &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                         &(n i)) /\
        &0 < Im z
        ==> ((\i. (Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
                   Cx(&N) pow 3 *
                   vsum {(s:int,t:int,u:int) |
                         &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                         &(n i)}
                        (ternary_fourier N c)) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(n i)) *
                       Cx(&d) * z / (Cx(&4) * Cx(&N) pow 2)))
             sums ternary_theta c (Cx(&2) * --inv z / Cx(&(8 * d)))
                                  (Cx(&1) * --inv z / Cx(&(8 * d)))
                                  (Cx(&8) * --inv z / Cx(&(8 * d))) /
                  csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TCU_THETA_CUSP;
    GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  ASM_SMT_TAC[TERNARY_THETA_SERIES; TCU_PERIODIC_BOUNDED; TCU_FOURIER_PERIODIC;
    CX_POW; CX_MUL; IM_MUL_CX; IM_DIV_CX; REAL_LT_MUL;
    REAL_LT_DIV; REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* The support of the transform of the weight (times a factor of period      *)
(* c): d divides 4 s^2 + 8 t^2 + u^2. At the cusp 0 the translation          *)
(* z -> z + d gives the parity of u, and the value of the form is            *)
(* d (4 i + j).                                                              *)
(* ------------------------------------------------------------------------- *)

let TCU_WEIGHT_FOURIER_SUPPORT = prove
 (`!j d w c e s t u.
        squarefree d /\ (d == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\
        ~(c = 0) /\ coprime(c,d) /\ 2 divides c /\ ternary_periodic c e /\
        ~(ternary_fourier (c * d) (\v. tunnell_weight j d w v * e v)
                          (s,t,u) = Cx(&0))
        ==> (?m. &4 * s pow 2 + &8 * t pow 2 + u pow 2 = &(d * m)) /\
            (1 < d ==> ~(s = &0 /\ t = &0 /\ u = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TCU_CONG_1_8) THEN
  MATCH_MP_TAC TCU_FOURIER_SUPPORT THEN MAP_EVERY EXISTS_TAC [`c:num`;
    `\(x:int,y:int,z:int). (if (x == &0) (mod &2) /\ (y == &1) (mod &2) then
    Cx(real_of_int(tunnell_sign (x,y,z) pow j)) else Cx(&0)) *
    (e:int#int#int->complex) (x,y,z)`; `w:int#int#int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ternary_periodic] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN BINOP_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ternary_periodic]) THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(((x:int) == &0) (mod &2) <=> ((x':int) == &0) (mod &2)) /\
      (((y:int) == &1) (mod &2) <=> ((y':int) == &1) (mod &2)) /\
      (((z:int) == &0) (mod &2) <=> ((z':int) == &0) (mod &2))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `2 divides c` THEN REWRITE_TAC[num_divides] THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
      SPEC_TAC(`&2:int`,`m:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_REWRITE_TAC[TCU_SIGN_PARITY]];
    UNDISCH_TAC
     `~(ternary_fourier (c * d) (\v. tunnell_weight j d w v * e v)
                        (s,t,u) = Cx(&0))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; tunnell_weight;
      COMPLEX_MUL_AC]]);;

let TCU_CONG_CANCEL = prove
 (`!a (x:int) y n.
        ~(a = 0)
        ==> ((x * &a == &(y * a)) (mod &(n * a)) <=> (x == &y) (mod &n))`,
  ASM_SMT_TAC[INT_OF_NUM_MUL; INT_CONG_MULT_LCANCEL_ALL]);;

let TCU_FOURIER_PARITY_S = prove
 (`!d w s t u.
        ODD d
        ==> (~(ternary_fourier (2 * d) (tunnell_weight 1 d w) (s,t,u) =
               Cx(&0))
             ==> (u == &1) (mod &2)) /\
            (~(ternary_fourier (2 * d) (tunnell_weight 0 d w) (s,t,u) =
               Cx(&0))
             ==> (u == &0) (mod &2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[] THEN DISCH_TAC THENL
   [MP_TAC(SPECL
     [`2 * d`; `tunnell_weight 1 d w`; `&0:int`; `&0:int`; `&d:int`;
      `--Cx(&1) pow 1`; `s:int`; `t:int`; `u:int`]
     TCU_FOURIER_SHIFT_ZERO);
    MP_TAC(SPECL
     [`2 * d`; `tunnell_weight 0 d w`; `&0:int`; `&0:int`; `&d:int`;
      `--Cx(&1) pow 0`; `s:int`; `t:int`; `u:int`]
     TCU_FOURIER_SHIFT_ZERO)] THEN
  ASM_SIMP_TAC[TCU_WEIGHT_PERIODIC; TCU_WEIGHT_SHIFT_Z; INT_ADD_RID;
               MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INT_MUL_RZERO; INT_ADD_LID; COMPLEX_POW_1; complex_pow;
    COMPLEX_MUL_LID; COMPLEX_MUL_LNEG; TCU_CEXP_EQ_NEG1; TCU_CEXP_EQ_1;
    MULT_EQ_0; ARITH_EQ] THENL
   [MP_TAC(SPECL [`d:num`; `u:int`; `1`; `2`] TCU_CONG_CANCEL);
    MP_TAC(SPECL [`d:num`; `u:int`; `0`; `2`] TCU_CONG_CANCEL)] THEN
  ASM_SMT_TAC[]);;

let TCU_LEVEL_S = prove
 (`!d m (s:int) (t:int) (u:int) j.
        (d == 1) (mod 8) /\ j <= 1 /\
        &4 * s pow 2 + &8 * t pow 2 + u pow 2 = &(d * m) /\
        (u == &j) (mod &2)
        ==> ?i. m = 4 * i + j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(m == j) (mod 4)` MP_TAC THENL
   [SUBGOAL_THEN `(d * m == j) (mod 4) /\ (d == 1) (mod 4)` MP_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[num_congruent] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `((u:int) == &j) (mod &2)` THEN
        REWRITE_TAC[INT_CONG; int_divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
        EXISTS_TAC `(s:int) pow 2 + &2 * t pow 2 + a * &j + a pow 2` THEN
        SUBGOAL_THEN `(&j:int) * &j = &j` MP_TAC THENL
         [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
          FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
           (ARITH_RULE `j <= 1 ==> j = 0 \/ j = 1`)) THEN
          REWRITE_TAC[ARITH];
          POP_ASSUM MP_TAC THEN CONV_TAC INT_RING];
        UNDISCH_TAC `(d == 1) (mod 8)` THEN
        REWRITE_TAC[ARITH_RULE `8 = 2 * 4`] THEN
        SPEC_TAC(`4`,`n:num`) THEN CONV_TAC NUMBER_RULE];
      SPEC_TAC(`4`,`n:num`) THEN CONV_TAC NUMBER_RULE];
    SUBGOAL_THEN `j < 4` (fun th -> SIMP_TAC[th; CONG_CASE]) THENL
     [ASM_ARITH_TAC; MESON_TAC[MULT_SYM]]]);;

let TCU_IM_NEG_INV1 = prove
 (`!z. &0 < Im z ==> &0 < Im(--inv z)`,
  REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]);;

let TCU_SERIES_S_GEN = prove
 (`!j d w z.
        j <= 1 /\ squarefree d /\ (d == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\ &0 < Im z
        ==> ((\k. (Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
                   Cx(&(2 * d)) pow 3 *
                   vsum {(s:int,t:int,u:int) |
                         &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                         &(d * (4 * k + j))}
                        (ternary_fourier (2 * d) (tunnell_weight j d w))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(4 * k + j) / &16) * z))
             sums ternary_theta (tunnell_weight j d w)
                    (Cx(&2) * --inv z / Cx(&(8 * d)))
                    (Cx(&1) * --inv z / Cx(&(8 * d)))
                    (Cx(&8) * --inv z / Cx(&(8 * d))) /
                  csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TCU_CONG_1_8) THEN
  MP_TAC(ISPECL
   [`d:num`; `2 * d`; `tunnell_weight j d w`; `\i. d * (4 * i + j)`;
    `z:complex`] TCU_CUSP_SERIES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[TCU_WEIGHT_PERIODIC]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[INT_MUL_LID] THEN
    MP_TAC(ISPECL
     [`j:num`; `d:num`; `w:int#int#int`; `2`; `\v:int#int#int. Cx(&1)`;
      `s:int`; `t:int`; `u:int`] TCU_WEIGHT_FOURIER_SUPPORT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; ETA_AX; ARITH_EQ; COPRIME_2;
                    DIVIDES_REFL; ternary_periodic] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num` o CONJUNCT1) THEN
    MP_TAC(SPEC_ALL TCU_LEVEL_S) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(SPEC_ALL TCU_FOURIER_PARITY_S) THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; CX_MUL; CX_DIV;
                CX_ADD] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The expansions at the cusp 0.                                             *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_SERIES_S = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> ?b:num->complex.
               !z. &0 < Im z
                   ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                        Cx(&(4 * k + 1) / &16) * z))
                        sums tunnell_series d w (--inv z) /
                             csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\k. Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
        Cx(&(2 * d)) pow 3 *
        vsum {(s:int,t:int,u:int) |
              &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
              &(d * (4 * k + 1))}
             (ternary_fourier (2 * d) (tunnell_weight 1 d w))` THEN
  ASM_SMT_TAC[TCU_SERIES_S_GEN; TCU_SERIES_THETA; TCU_IM_NEG_INV1]);;

let TCU_FORM_EQ_0 = prove
 (`!s t u:int. &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &0 <=>
               s = &0 /\ t = &0 /\ u = &0`,
  ASM_SMT_TAC[INT_LE_POW_2; INT_POW_EQ_0]);;

let TUNNELL_COUNT_SERIES_S = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> ?b:num->complex.
               (1 < d ==> b 0 = Cx(&0)) /\
               !z. &0 < Im z
                   ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                        Cx(&k / &4) * z))
                        sums tunnell_count_series d w (--inv z) /
                             csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\k. Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
        Cx(&(2 * d)) pow 3 *
        vsum {(s:int,t:int,u:int) |
              &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
              &(d * (4 * k + 0))}
             (ternary_fourier (2 * d) (tunnell_weight 0 d w))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[FORALL_PAIR_THM; TCU_IN_TRIPLE; MULT_CLAUSES; ADD_CLAUSES;
                TCU_FORM_EQ_0; COMPLEX_VEC_0] THEN
    MAP_EVERY X_GEN_TAC [`s:int`; `t:int`; `u:int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`0`; `d:num`; `w:int#int#int`; `2`; `\v:int#int#int. Cx(&1)`;
      `s:int`; `t:int`; `u:int`] TCU_WEIGHT_FOURIER_SUPPORT) THEN
    ASM_SIMP_TAC[TCU_CONG_1_8; COMPLEX_MUL_RID; ETA_AX; ARITH_EQ; COPRIME_2;
      DIVIDES_REFL; ternary_periodic];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`0`; `d:num`; `w:int#int#int`; `z:complex`]
      TCU_SERIES_S_GEN) THEN
    ASM_REWRITE_TAC[LE_0] THEN
    MP_TAC(SPECL [`d:num`; `w:int#int#int`; `--inv(z:complex)`]
      TCU_SERIES_THETA) THEN
    ASM_SIMP_TAC[TCU_IM_NEG_INV1] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The shift by 1/2 multiplies the term of a vector v by                     *)
(* exp(2 pi i Q0(v) / (16 d)); on the support of the weight this is          *)
(* exp(2 pi i d Q0(v) / 16), a function of period 8 that changes sign        *)
(* under x -> x + 2 d (x even), y -> y + 4 d (y odd) and z -> z + d.         *)
(* ------------------------------------------------------------------------- *)

let tunnell_half_twist = new_definition
 `tunnell_half_twist (d:num) (v:int#int#int) =
        cexp(Cx(&2) * Cx pi * ii *
             Cx(real_of_int(&d * tunnell_q0 v)) / Cx(&16))`;;

let TCU_Q0_CONG_16 = prove
 (`!x y z x' y' z'.
        (x == x') (mod &8) /\ (y == y') (mod &8) /\ (z == z') (mod &8)
        ==> (tunnell_q0 (x,y,z) == tunnell_q0 (x',y',z')) (mod &16)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG; int_divides; tunnell_q0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:int`) (X_CHOOSE_TAC `c:int`))) THEN
  EXISTS_TAC
   `&2 * a * x' + &8 * a pow 2 + b * y' + &4 * b pow 2 +
    &8 * c * z' + &32 * (c:int) pow 2` THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC INT_RING);;

let TCU_HALF_TWIST_PERIODIC = prove
 (`!d. ternary_periodic 8 (tunnell_half_twist d)`,
  GEN_TAC THEN REWRITE_TAC[ternary_periodic; tunnell_half_twist] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TCU_Q0_CONG_16) THEN DISCH_TAC THEN
  MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
  ASM_SIMP_TAC[INT_CONG_LMUL]);;

let TCU_CEXP_HALF = prove
 (`!a b. (a == b + &8) (mod &16)
         ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a) / Cx(&16)) =
             --cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int b) / Cx(&16))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CEXP_2PI_II_INT_CONG) THEN
  REWRITE_TAC[TCU_CEXP_ADD] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(real_of_int(&8)) / Cx(&16) = ii * Cx pi`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_II_PI] THEN CONV_TAC COMPLEX_RING]);;

let TCU_ODD_CONG = prove
 (`!d. ODD d ==> (&d:int == &1) (mod &2)`,
  ASM_SMT_TAC[num_congruent; CONG]);;

let TCU_CONG_8_ODD = prove
 (`!p:int. (p == &1) (mod &2) ==> (&8 * p == &8) (mod &16)`,
  GEN_TAC THEN REWRITE_TAC[INT_ARITH `&16:int = &8 * &2`] THEN
  SPEC_TAC(`&2:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let TCU_HALF_TWIST_SHIFT = prove
 (`!d x y z.
        ODD d
        ==> ((x == &0) (mod &2)
             ==> tunnell_half_twist d (x + &(2 * d),y,z) =
                 --tunnell_half_twist d (x,y,z)) /\
            ((y == &1) (mod &2)
             ==> tunnell_half_twist d (x,y + &(4 * d),z) =
                 --tunnell_half_twist d (x,y,z)) /\
            tunnell_half_twist d (x,y,z + &d) =
            --tunnell_half_twist d (x,y,z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TCU_ODD_CONG) THEN
  REWRITE_TAC[tunnell_half_twist] THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  TRY DISCH_TAC THEN MATCH_MP_TAC TCU_CEXP_HALF THEN
  REWRITE_TAC[tunnell_q0; GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(MESON[TCU_CONG_8_ODD; INTEGER_RULE
    `(p:int == q) (mod n) ==> (b + p == b + q) (mod n)`]
   `!k:int. a = b + &8 * k /\ (k == &1) (mod &2)
            ==> (a == b + &8) (mod &16)`) THENL
   [EXISTS_TAC `&d * &d * (x + &d):int`;
    EXISTS_TAC `&d * &d * (y + &2 * &d):int`;
    EXISTS_TAC `&d * &d * (&2 * z + &d):int`] THEN
  (CONJ_TAC THENL [CONV_TAC INT_RING; ALL_TAC]) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`&2:int`,`m:int`) THEN
  CONV_TAC INTEGER_RULE);;

let TCU_THETA_HALF = prove
 (`!j d w z.
        squarefree d /\ (d == 1) (mod 8)
        ==> ternary_theta (tunnell_weight j d w)
              (Cx(&2) * (z + Cx(&1 / &2)) / Cx(&(8 * d)))
              (Cx(&1) * (z + Cx(&1 / &2)) / Cx(&(8 * d)))
              (Cx(&8) * (z + Cx(&1 / &2)) / Cx(&(8 * d))) =
            ternary_theta
              (\v. tunnell_weight j d w v * tunnell_half_twist d v)
              (Cx(&2) * z / Cx(&(8 * d))) (Cx(&1) * z / Cx(&(8 * d)))
              (Cx(&8) * z / Cx(&(8 * d)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ternary_theta] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `t:int`] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; TCU_CEXP_FORM] THEN
  ASM_CASES_TAC `tunnell_weight j d w (x,y,t) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`j:num`; `d:num`; `w:int#int#int`; `x:int`; `y:int`;
                `t:int`] TCU_WEIGHT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  ASM_REWRITE_TAC[tunnell_half_twist; INT_MUL_LID; GSYM tunnell_q0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TCU_CONG_1_8) THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii *
         Cx(real_of_int(&d * &(d * (8 * i + 1)))) / Cx(&16)) =
    cexp(Cx(&2) * Cx pi * ii *
         Cx(real_of_int(&(8 * i + 1))) / Cx(&16))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CEXP_2PI_II_INT_CONG THEN
    UNDISCH_TAC `(d == 1) (mod 8)` THEN
    REWRITE_TAC[CONG_TO_1; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD; INT_CONG;
                int_divides] THEN
    EXISTS_TAC `(&m + &4 * &m pow 2) * (&8 * &i + &1):int` THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_of_num_th; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
                CX_MUL; CX_ADD; CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]]);;

let TCU_WEIGHT_HALF_PERIODIC = prove
 (`!j d w. ODD d
           ==> ternary_periodic (8 * d)
                 (\v. tunnell_weight j d w v * tunnell_half_twist d v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ternary_periodic] THEN
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [MP_TAC(SPEC_ALL TCU_WEIGHT_PERIODIC) THEN
    ASM_REWRITE_TAC[ternary_periodic] THEN DISCH_THEN MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH `&8:int = &2 * &4`] THEN
    SPEC_TAC(`&4:int`,`k:int`) THEN SPEC_TAC(`&2:int`,`m:int`) THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC(REWRITE_RULE[ternary_periodic] TCU_HALF_TWIST_PERIODIC) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`&8:int`,`m:int`) THEN CONV_TAC INTEGER_RULE]);;

let TCU_WEIGHT_HALF_SHIFT = prove
 (`!j d w x y z.
        ODD d
        ==> tunnell_weight j d w (x + &(2 * d),y,z) *
            tunnell_half_twist d (x + &(2 * d),y,z) =
            --(tunnell_weight j d w (x,y,z) *
               tunnell_half_twist d (x,y,z)) /\
            tunnell_weight j d w (x,y + &(4 * d),z) *
            tunnell_half_twist d (x,y + &(4 * d),z) =
            --(tunnell_weight j d w (x,y,z) *
               tunnell_half_twist d (x,y,z)) /\
            tunnell_weight j d w (x,y,z + &d) *
            tunnell_half_twist d (x,y,z + &d) =
            --(--Cx(&1) pow j) *
            tunnell_weight j d w (x,y,z) * tunnell_half_twist d (x,y,z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TCU_WEIGHT_PERIODIC) THEN
  ASM_REWRITE_TAC[ternary_periodic] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TCU_HALF_TWIST_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `tunnell_weight j d w (x + &(2 * d),y,z) =
      tunnell_weight j d w (x,y,z)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      SPEC_TAC(`&(2 * d):int`,`m:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `((x:int) == &0) (mod &2)` THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[tunnell_weight; COMPLEX_MUL_LZERO;
                      COMPLEX_NEG_0]];
    SUBGOAL_THEN
     `tunnell_weight j d w (x,y + &(4 * d),z) =
      tunnell_weight j d w (x,y,z)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH `&4:int = &2 * &2`] THEN
      SPEC_TAC(`&2:int`,`m:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_CASES_TAC `((y:int) == &1) (mod &2)` THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[tunnell_weight; COMPLEX_MUL_LZERO;
                      COMPLEX_NEG_0]];
    ASM_SIMP_TAC[TCU_WEIGHT_SHIFT_Z] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The support of the transform at the cusp 1/2: s = 2 (mod 4), t odd,       *)
(* u = 0 (mod 8) for the sums and u = 4 (mod 8) for the counts; the value    *)
(* of the form is 8 d (8 i + 3) or 8 d (8 i + 5).                            *)
(* ------------------------------------------------------------------------- *)

let TCU_FOURIER_PARITY_HALF = prove
 (`!j d w s t u.
        ODD d /\
        ~(ternary_fourier (8 * d)
            (\v. tunnell_weight j d w v * tunnell_half_twist d v)
            (s,t,u) = Cx(&0))
        ==> (s == &2) (mod &4) /\ (t == &1) (mod &2) /\
            (j = 1 ==> (u == &0) (mod &8)) /\
            (j = 0 ==> (u == &4) (mod &8))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TCU_WEIGHT_HALF_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`8 * d`; `\v. tunnell_weight j d w v * tunnell_half_twist d v`;
      `&(2 * d):int`; `&0:int`; `&0:int`; `--Cx(&1)`;
      `s:int`; `t:int`; `u:int`] TCU_FOURIER_SHIFT_ZERO) THEN
    ASM_SIMP_TAC[TCU_WEIGHT_HALF_SHIFT; INT_ADD_RID; MULT_EQ_0; ARITH_EQ;
      COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; INT_MUL_RZERO] THEN
    SUBGOAL_THEN `8 * d = 2 * (4 * d)` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TCU_CEXP_EQ_NEG1; MULT_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPECL [`2 * d`; `s:int`; `2`; `4`] TCU_CONG_CANCEL) THEN
    ASM_SMT_TAC[];
    MP_TAC(ISPECL
     [`8 * d`; `\v. tunnell_weight j d w v * tunnell_half_twist d v`;
      `&0:int`; `&(4 * d):int`; `&0:int`; `--Cx(&1)`;
      `s:int`; `t:int`; `u:int`] TCU_FOURIER_SHIFT_ZERO) THEN
    ASM_SIMP_TAC[TCU_WEIGHT_HALF_SHIFT; INT_ADD_RID; MULT_EQ_0; ARITH_EQ;
      COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; INT_MUL_RZERO; INT_ADD_LID] THEN
    SUBGOAL_THEN `8 * d = 2 * (4 * d)` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TCU_CEXP_EQ_NEG1; MULT_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPECL [`4 * d`; `t:int`; `1`; `2`] TCU_CONG_CANCEL) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ; MULT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`8 * d`; `\v. tunnell_weight 1 d w v * tunnell_half_twist d v`;
      `&0:int`; `&0:int`; `&d:int`; `--(--Cx(&1) pow 1)`;
      `s:int`; `t:int`; `u:int`] TCU_FOURIER_SHIFT_ZERO) THEN
    ASM_SIMP_TAC[TCU_WEIGHT_HALF_SHIFT; INT_ADD_RID; MULT_EQ_0; ARITH_EQ;
      COMPLEX_POW_1; COMPLEX_NEG_NEG; COMPLEX_MUL_LID; INT_MUL_RZERO;
      INT_ADD_LID; TCU_CEXP_EQ_1] THEN
    MP_TAC(SPECL [`d:num`; `u:int`; `0`; `8`] TCU_CONG_CANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`8 * d`; `\v. tunnell_weight 0 d w v * tunnell_half_twist d v`;
      `&0:int`; `&0:int`; `&d:int`; `--(--Cx(&1) pow 0)`;
      `s:int`; `t:int`; `u:int`] TCU_FOURIER_SHIFT_ZERO) THEN
    ASM_SIMP_TAC[TCU_WEIGHT_HALF_SHIFT; INT_ADD_RID; MULT_EQ_0; ARITH_EQ;
      complex_pow; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; INT_MUL_RZERO;
      INT_ADD_LID] THEN
    SUBGOAL_THEN `8 * d = 2 * (4 * d)` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[TCU_CEXP_EQ_NEG1; MULT_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPECL [`d:num`; `u:int`; `4`; `8`] TCU_CONG_CANCEL) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 * 4 * d = 8 * d`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let TCU_LEVEL_HALF = prove
 (`!d m (s:int) (t:int) (u:int) r.
        (d == 1) (mod 8) /\
        &4 * s pow 2 + &8 * t pow 2 + u pow 2 = &(d * m) /\
        (s == &2) (mod &4) /\ (t == &1) (mod &2) /\
        ((u == &0) (mod &8) /\ r = 3 \/ (u == &4) (mod &8) /\ r = 5)
        ==> ?i. m = 8 * (8 * i + r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TCU_ODD_SQUARE) THEN
  REWRITE_TAC[INT_CONG; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  SUBGOAL_THEN `(m == 8 * r) (mod 64) /\ 8 * r < 64` MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[CONG_CASE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC] THEN
  SUBGOAL_THEN `(d * m == 8 * r) (mod 64) /\ 8 * r < 64` MP_TAC THENL
   [REWRITE_TAC[num_congruent] THEN
    UNDISCH_THEN `&4 * (s:int) pow 2 + &8 * t pow 2 + u pow 2 = &(d * m)`
     (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[INT_CONG; int_divides; INT_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
    CONV_TAC NUM_REDUCE_CONV THENL
     [EXISTS_TAC `a + (a:int) pow 2 + b + c pow 2`;
      EXISTS_TAC `a + (a:int) pow 2 + b + c + c pow 2`] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INT_RING;
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(d == 1) (mod 8)` THEN
    REWRITE_TAC[ARITH_RULE `64 = 8 * 8`] THEN
    SPEC_TAC(`8`,`n:num`) THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The expansions at the cusp 1/2.                                           *)
(* ------------------------------------------------------------------------- *)

let TCU_SERIES_HALF_GEN = prove
 (`!j r d w z.
        (j = 1 /\ r = 3 \/ j = 0 /\ r = 5) /\
        squarefree d /\ (d == 1) (mod 8) /\
        (!p. prime p /\ p divides d ==> cone_vector p w) /\ &0 < Im z
        ==> ((\k. (Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
                   Cx(&(8 * d)) pow 3 *
                   vsum {(s:int,t:int,u:int) |
                         &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                         &(d * (8 * (8 * k + r)))}
                        (ternary_fourier (8 * d)
                          (\v. tunnell_weight j d w v *
                               tunnell_half_twist d v))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(&(8 * k + r) / &32) * z))
             sums ternary_theta (tunnell_weight j d w)
                    (Cx(&2) * (--inv z + Cx(&1 / &2)) / Cx(&(8 * d)))
                    (Cx(&1) * (--inv z + Cx(&1 / &2)) / Cx(&(8 * d)))
                    (Cx(&8) * (--inv z + Cx(&1 / &2)) / Cx(&(8 * d))) /
                  csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TCU_CONG_1_8) THEN
  ASM_SIMP_TAC[TCU_THETA_HALF] THEN
  MP_TAC(ISPECL
   [`d:num`; `8 * d`;
    `\v. tunnell_weight j d w v * tunnell_half_twist d v`;
    `\i. d * (8 * (8 * i + r))`; `z:complex`] TCU_CUSP_SERIES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[TCU_WEIGHT_HALF_PERIODIC]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[INT_MUL_LID] THEN
    MP_TAC(ISPECL
     [`j:num`; `d:num`; `w:int#int#int`; `8`; `tunnell_half_twist d`;
      `s:int`; `t:int`; `u:int`] TCU_WEIGHT_FOURIER_SUPPORT) THEN
    ASM_REWRITE_TAC[ARITH_EQ; TCU_HALF_TWIST_PERIODIC] THEN ANTS_TAC THENL
     [REWRITE_TAC[DIVIDES_2; ARITH] THEN
      REWRITE_TAC[ARITH_RULE `8 = 2 * 2 * 2`; COPRIME_LMUL] THEN
      ASM_REWRITE_TAC[COPRIME_2];
      DISCH_THEN(X_CHOOSE_TAC `m:num` o CONJUNCT1)] THEN
    MP_TAC(SPEC_ALL TCU_FOURIER_PARITY_HALF) THEN
    ASM_SMT_TAC[TCU_LEVEL_HALF];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; CX_MUL; CX_DIV;
                CX_ADD] THEN
    SUBGOAL_THEN `~(Cx(&d) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]]);;

let TCU_IM_HALF = prove
 (`!z. &0 < Im z ==> &0 < Im(--inv z + Cx(&1 / &2))`,
  SIMP_TAC[IM_ADD; IM_CX; REAL_ADD_RID; TCU_IM_NEG_INV1]);;

let TUNNELL_SERIES_HALF_S = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> ?c:num->complex.
               !z. &0 < Im z
                   ==> ((\k. c k * cexp(Cx(&2) * Cx pi * ii *
                                        Cx(&(8 * k + 3) / &32) * z))
                        sums tunnell_series d w (--inv z + Cx(&1 / &2)) /
                             csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\k. Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
        Cx(&(8 * d)) pow 3 *
        vsum {(s:int,t:int,u:int) |
              &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
              &(d * (8 * (8 * k + 3)))}
             (ternary_fourier (8 * d)
               (\v. tunnell_weight 1 d w v * tunnell_half_twist d v))` THEN
  ASM_SIMP_TAC[TCU_SERIES_HALF_GEN; TCU_SERIES_THETA; TCU_IM_HALF]);;

let TUNNELL_COUNT_SERIES_HALF_S = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> ?c:num->complex.
               !z. &0 < Im z
                   ==> ((\k. c k * cexp(Cx(&2) * Cx pi * ii *
                                        Cx(&(8 * k + 5) / &32) * z))
                        sums tunnell_count_series d w
                               (--inv z + Cx(&1 / &2)) /
                             csqrt(--ii * z) pow 3) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\k. Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
        Cx(&(8 * d)) pow 3 *
        vsum {(s:int,t:int,u:int) |
              &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
              &(d * (8 * (8 * k + 5)))}
             (ternary_fourier (8 * d)
               (\v. tunnell_weight 0 d w v * tunnell_half_twist d v))` THEN
  ASM_SIMP_TAC[TCU_SERIES_HALF_GEN; TCU_SERIES_THETA; TCU_IM_HALF]);;

(* ------------------------------------------------------------------------- *)
(* The case d = 1: the weights are products of functions of one              *)
(* variable, so the transform is a product of three sums over the            *)
(* residues. With r = exp(2 pi i / 16) the sums are polynomials in r,        *)
(* and r^8 = -1.                                                             *)
(* ------------------------------------------------------------------------- *)

let TCU_WEIGHT_1 = prove
 (`!j w x y z.
        tunnell_weight j 1 w (x,y,z) =
        (if (x == &0) (mod &2) then Cx(&1) else Cx(&0)) *
        (if (y == &1) (mod &2) then Cx(&1) else Cx(&0)) *
        Cx(real_of_int((if (z == &0) (mod &2) then &1 else -- &1) pow j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tunnell_weight; TCU_SIGN_PARITY] THEN
  SUBGOAL_THEN `{p | prime p /\ p divides 1} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; DIVIDES_ONE] THEN
    MESON_TAC[PRIME_1];
    ASM_SMT_TAC[IPRODUCT_CLAUSES; COMPLEX_MUL_RID;
      COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]]);;

let TCU_HALF_TWIST_1 = prove
 (`!x y z.
        tunnell_half_twist 1 (x,y,z) =
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&2 * x pow 2)) / Cx(&16)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(y pow 2)) / Cx(&16)) *
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&8 * z pow 2)) / Cx(&16))`,
  REWRITE_TAC[tunnell_half_twist; tunnell_q0; INT_MUL_LID; TCU_CEXP_ADD]);;

let TCU_FOURIER_PRODUCT = prove
 (`!N f g h s t u.
        ternary_fourier N (\(x,y,z). f x * g y * h z) (s,t,u) =
        vsum {x:int | &0 <= x /\ x < &N}
             (\x. f x * cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(s * x)) / Cx(&N))) *
        vsum {y:int | &0 <= y /\ y < &N}
             (\y. g y * cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(t * y)) / Cx(&N))) *
        vsum {z:int | &0 <= z /\ z < &N}
             (\z. h z * cexp(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(u * z)) / Cx(&N)))`,
  REPEAT GEN_TAC THEN SIMP_TAC[ternary_fourier; GSYM TCU_VSUM_MUL3;
    TCU_FINITE_RESIDUES] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let TCU_FOURIER_WEIGHT_1 = prove
 (`!N j w s t u.
        ternary_fourier N (tunnell_weight j 1 w) (s,t,u) =
        vsum {x:int | &0 <= x /\ x < &N}
             (\x. (if (x == &0) (mod &2) then Cx(&1) else Cx(&0)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(s * x)) / Cx(&N))) *
        vsum {y:int | &0 <= y /\ y < &N}
             (\y. (if (y == &1) (mod &2) then Cx(&1) else Cx(&0)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(t * y)) / Cx(&N))) *
        vsum {z:int | &0 <= z /\ z < &N}
             (\z. Cx(real_of_int
                      ((if (z == &0) (mod &2) then &1 else -- &1) pow j)) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(u * z)) / Cx(&N)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM TCU_FOURIER_PRODUCT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; TCU_WEIGHT_1]);;

let TCU_FOURIER_HALF_WEIGHT_1 = prove
 (`!N j w s t u.
        ternary_fourier N
          (\v. tunnell_weight j 1 w v * tunnell_half_twist 1 v) (s,t,u) =
        vsum {x:int | &0 <= x /\ x < &N}
             (\x. ((if (x == &0) (mod &2) then Cx(&1) else Cx(&0)) *
                   cexp(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(&2 * x pow 2)) / Cx(&16))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(s * x)) / Cx(&N))) *
        vsum {y:int | &0 <= y /\ y < &N}
             (\y. ((if (y == &1) (mod &2) then Cx(&1) else Cx(&0)) *
                   cexp(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(y pow 2)) / Cx(&16))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(t * y)) / Cx(&N))) *
        vsum {z:int | &0 <= z /\ z < &N}
             (\z. (Cx(real_of_int
                       ((if (z == &0) (mod &2) then &1 else -- &1) pow j)) *
                   cexp(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(&8 * z pow 2)) / Cx(&16))) *
                  cexp(Cx(&2) * Cx pi * ii *
                       Cx(real_of_int(u * z)) / Cx(&N)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM TCU_FOURIER_PRODUCT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; TCU_WEIGHT_1; TCU_HALF_TWIST_1;
    COMPLEX_MUL_AC]);;

let TCU_ROOT16 = prove
 (`?r. r pow 8 = --Cx(&1) /\
       (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&16)) =
            r pow m) /\
       (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&8)) =
            r pow (2 * m)) /\
       (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&2)) =
            r pow (8 * m))`,
  EXISTS_TAC `cexp(Cx(&2) * Cx pi * ii / Cx(&16))` THEN
  REWRITE_TAC[GSYM CEXP_N; int_of_num_th; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `Cx(&8) * Cx(&2) * Cx pi * ii / Cx(&16) = ii * Cx pi`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; REWRITE_TAC[CEXP_II_PI]];
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD;
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD;
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD]);;

let TCU_POW_MOD_16 = prove
 (`!r n. r pow 8 = --Cx(&1) ==> r pow n = r pow (n MOD 16)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [MATCH_MP DIVISION (ARITH_RULE `~(16 = 0)`)] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; ARITH_RULE `q * 16 = 8 * 2 * q`] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE; ARITH;
              COMPLEX_MUL_LID]);;

let TCU_BASE_VALUES = prove
 (`!r w. r pow 8 = --Cx(&1) /\
         (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&16)) =
              r pow m) /\
         (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&8)) =
              r pow (2 * m)) /\
         (!m. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&m)) / Cx(&2)) =
              r pow (8 * m))
         ==> ternary_fourier 2 (tunnell_weight 1 1 w) (&0,&0,&1) = Cx(&2) /\
             ternary_fourier 2 (tunnell_weight 0 1 w) (&0,&0,&0) = Cx(&2) /\
             ternary_fourier 8
               (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)
               (&2,&1,&0) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)
               (&2,&7,&0) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)
               (&6,&1,&0) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)
               (&6,&7,&0) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)
               (&2,&1,&4) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)
               (&2,&7,&4) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)
               (&6,&1,&4) = Cx(&64) * (r pow 3 + r pow 15) /\
             ternary_fourier 8
               (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)
               (&6,&7,&4) = Cx(&64) * (r pow 3 + r pow 15)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TCU_FOURIER_HALF_WEIGHT_1; TCU_FOURIER_WEIGHT_1] THEN
  REPEAT CONJ_TAC THEN
  SIMP_TAC[TCU_VSUM_RESIDUES_NUMSEG; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_ASSUM(fun th ->
    ONCE_REWRITE_TAC[MATCH_MP TCU_POW_MOD_16 th]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `r pow 8 = --Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The vectors of the lowest level in the support of the transform:          *)
(* (0,0,+-1) and (0,0,0) at the cusp 0, (+-2,+-1,0) and (+-2,+-1,+-4) at     *)
(* the cusp 1/2; the sums of the transform over them are not 0.              *)
(* ------------------------------------------------------------------------- *)

let TCU_SQ_GE_4 = prove
 (`!s:int. (s == &2) (mod &4) ==> &4 <= s pow 2`,
  GEN_TAC THEN REWRITE_TAC[INT_CONG; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  MP_TAC(SPEC `a:int` INT_ABS_LE_POW_2) THEN
  SUBGOAL_THEN `(s:int) pow 2 = &4 + &16 * (a pow 2 + a)` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; INT_ARITH_TAC]);;

let TCU_SQ_GE_16 = prove
 (`!u:int. (u == &4) (mod &8) ==> &16 <= u pow 2`,
  GEN_TAC THEN REWRITE_TAC[INT_CONG; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  MP_TAC(SPEC `a:int` INT_ABS_LE_POW_2) THEN
  SUBGOAL_THEN `(u:int) pow 2 = &16 + &64 * (a pow 2 + a)` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; INT_ARITH_TAC]);;

let TCU_SQ_GE_1 = prove
 (`!t:int. (t == &1) (mod &2) ==> &1 <= t pow 2`,
  ASM_SMT_TAC[TCU_ODD_SQUARE; INT_CONG; int_divides; INT_LE_POW_2]);;

let TCU_SQ_CASES = prove
 (`!x:int. (x pow 2 = &4 <=> x = &2 \/ x = -- &2) /\
           (x pow 2 = &1 <=> x = &1 \/ x = -- &1) /\
           (x pow 2 = &16 <=> x = &4 \/ x = -- &4)`,
  GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `((x:int) pow 2 = &4 <=> (x - &2) * (x + &2) = &0) /\
    (x pow 2 = &1 <=> (x - &1) * (x + &1) = &0) /\ (x pow 2 = &16 <=> (x - &4)
    * (x + &4) = &0)`; INT_ENTIRE] THEN INT_ARITH_TAC);;

let TCU_LEVEL_1 = prove
 (`!s t u:int.
        &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &1 <=>
        s = &0 /\ t = &0 /\ (u = &1 \/ u = -- &1)`,
  ASM_SMT_TAC[TCU_SQ_CASES; INT_POW_EQ_0; INT_LE_POW_2]);;

let TCU_LEVEL_24 = prove
 (`!s t u:int.
        &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &24 /\
        (s == &2) (mod &4) /\ (t == &1) (mod &2)
        ==> (s = &2 \/ s = -- &2) /\ (t = &1 \/ t = -- &1) /\ u = &0`,
  ASM_SMT_TAC[TCU_SQ_GE_4; TCU_SQ_GE_1; TCU_SQ_CASES; INT_POW_EQ_0;
    INT_LE_POW_2]);;

let TCU_LEVEL_40 = prove
 (`!s t u:int.
        &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &40 /\
        (s == &2) (mod &4) /\ (t == &1) (mod &2) /\ (u == &4) (mod &8)
        ==> (s = &2 \/ s = -- &2) /\ (t = &1 \/ t = -- &1) /\
            (u = &4 \/ u = -- &4)`,
  ASM_SMT_TAC[TCU_SQ_GE_4; TCU_SQ_GE_1; TCU_SQ_GE_16; TCU_SQ_CASES]);;

let TCU_FOURIER_NEG = prove
 (`!c s t u.
        ternary_fourier 2 c (s,t,-- &1) = ternary_fourier 2 c (s,t,&1) /\
        ternary_fourier 8 c (-- &2,t,u) = ternary_fourier 8 c (&6,t,u) /\
        ternary_fourier 8 c (s,-- &1,u) = ternary_fourier 8 c (s,&7,u) /\
        ternary_fourier 8 c (s,t,-- &4) = ternary_fourier 8 c (s,t,&4)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ternary_periodic] TCU_FOURIER_PERIODIC) THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let TCU_LEADING_SUMS = prove
 (`!w. ~(vsum {(s:int,t:int,u:int) |
               &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &1}
              (ternary_fourier 2 (tunnell_weight 1 1 w)) = Cx(&0)) /\
       ~(vsum {(s:int,t:int,u:int) |
               &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &0}
              (ternary_fourier 2 (tunnell_weight 0 1 w)) = Cx(&0)) /\
       ~(vsum {(s:int,t:int,u:int) |
               &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &24}
              (ternary_fourier 8
                (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)) =
         Cx(&0)) /\
       ~(vsum {(s:int,t:int,u:int) |
               &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &40}
              (ternary_fourier 8
                (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)) =
         Cx(&0))`,
  let HALF_TAC j lev =
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY;
                    TCU_IN_TRIPLE] THEN
        CONV_TAC INT_REDUCE_CONV;
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_PAIR_THM; TCU_IN_TRIPLE; IN_INSERT; NOT_IN_EMPTY;
                  PAIR_EQ; COMPLEX_VEC_0] THEN
      MAP_EVERY X_GEN_TAC [`s:int`; `t:int`; `u:int`] THEN
      REWRITE_TAC[TAUT `a /\ ~b ==> c <=> a /\ ~c ==> b`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [j; `1`; `w:int#int#int`; `s:int`; `t:int`; `u:int`]
        TCU_FOURIER_PARITY_HALF) THEN
      ASM_SMT_TAC[lev];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[TCU_FOURIER_NEG; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `r pow 8 = --Cx(&1)` THEN CONV_TAC COMPLEX_RING in
  GEN_TAC THEN X_CHOOSE_THEN `r:complex` MP_TAC TCU_ROOT16 THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(SPEC `w:int#int#int`
     (MATCH_MP TCU_BASE_VALUES th))) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{(s:int,t:int,u:int) |
       &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &1} =
      {(&0,&0,&1),(&0,&0,-- &1)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[TCU_LEVEL_1];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[TCU_FOURIER_NEG; COMPLEX_VEC_0] THEN
    CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN
     `{(s:int,t:int,u:int) |
       &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &0} =
      {(&0,&0,&0)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; TCU_IN_TRIPLE; IN_INSERT;
                  NOT_IN_EMPTY; PAIR_EQ; TCU_FORM_EQ_0];
      ASM_REWRITE_TAC[VSUM_SING] THEN CONV_TAC COMPLEX_RING];
    MP_TAC(ISPECL
     [`ternary_fourier 8
        (\v. tunnell_weight 1 1 w v * tunnell_half_twist 1 v)`;
      `{(&2:int,&1:int,&0:int),(&2,-- &1,&0),(-- &2,&1,&0),
        (-- &2,-- &1,&0)}`;
      `{(s:int,t:int,u:int) |
        &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &24}`]
     VSUM_SUPERSET) THEN
    HALF_TAC `1` TCU_LEVEL_24;
    MP_TAC(ISPECL
     [`ternary_fourier 8
        (\v. tunnell_weight 0 1 w v * tunnell_half_twist 1 v)`;
      `{(&2:int,&1:int,&4:int),(&2,&1,-- &4),(&2,-- &1,&4),
        (&2,-- &1,-- &4),(-- &2,&1,&4),(-- &2,&1,-- &4),
        (-- &2,-- &1,&4),(-- &2,-- &1,-- &4)}`;
      `{(s:int,t:int,u:int) |
        &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 = &40}`]
     VSUM_SUPERSET) THEN
    HALF_TAC `0` TCU_LEVEL_40]);;

(* ------------------------------------------------------------------------- *)
(* The lowest coefficients for d = 1.                                        *)
(* ------------------------------------------------------------------------- *)

let TCU_CONST_NZ = prove
 (`!d N. ~(d = 0) /\ ~(N = 0)
         ==> ~(Cx(sqrt(&2 * &d) * sqrt(&4 * &d) * sqrt(&d / &2)) /
               Cx(&N) pow 3 = Cx(&0))`,
  ASM_SMT_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0; CX_INJ; REAL_ENTIRE;
    SQRT_POS_LT]);;

let TCU_HYP_1 = prove
 (`!w. squarefree 1 /\ (1 == 1) (mod 8) /\
       (!p. prime p /\ p divides 1 ==> cone_vector p w)`,
  REWRITE_TAC[SQUAREFREE_1; CONG_REFL; DIVIDES_ONE] THEN
  MESON_TAC[PRIME_1]);;

let TUNNELL_BASE_LEADING = prove
 (`(?b:num->complex.
      ~(b 0 = Cx(&0)) /\
      !z. &0 < Im z
          ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                               Cx(&(4 * k + 1) / &16) * z))
               sums tunnell_series 1 (&0,&1,&0) (--inv z) /
                    csqrt(--ii * z) pow 3) (from 0)) /\
  (?c:num->complex.
      ~(c 0 = Cx(&0)) /\
      !z. &0 < Im z
          ==> ((\k. c k * cexp(Cx(&2) * Cx pi * ii *
                               Cx(&(8 * k + 3) / &32) * z))
               sums tunnell_series 1 (&0,&1,&0) (--inv z + Cx(&1 / &2)) /
                    csqrt(--ii * z) pow 3) (from 0)) /\
  (?b:num->complex.
      ~(b 0 = Cx(&0)) /\
      !z. &0 < Im z
          ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii * Cx(&k / &4) * z))
               sums tunnell_count_series 1 (&0,&1,&0) (--inv z) /
                    csqrt(--ii * z) pow 3) (from 0)) /\
  (?c:num->complex.
      ~(c 0 = Cx(&0)) /\
      !z. &0 < Im z
          ==> ((\k. c k * cexp(Cx(&2) * Cx pi * ii *
                               Cx(&(8 * k + 5) / &32) * z))
               sums tunnell_count_series 1 (&0,&1,&0)
                      (--inv z + Cx(&1 / &2)) /
                    csqrt(--ii * z) pow 3) (from 0))`,
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC
     `\k. Cx(sqrt(&2 * &1) * sqrt(&4 * &1) * sqrt(&1 / &2)) /
          Cx(&(2 * 1)) pow 3 *
          vsum {(s:int,t:int,u:int) |
                &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                &(1 * (4 * k + 1))}
               (ternary_fourier (2 * 1)
                 (tunnell_weight 1 1 (&0,&1,&0)))`;
    EXISTS_TAC
     `\k. Cx(sqrt(&2 * &1) * sqrt(&4 * &1) * sqrt(&1 / &2)) /
          Cx(&(8 * 1)) pow 3 *
          vsum {(s:int,t:int,u:int) |
                &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                &(1 * (8 * (8 * k + 3)))}
               (ternary_fourier (8 * 1)
                 (\v. tunnell_weight 1 1 (&0,&1,&0) v *
                      tunnell_half_twist 1 v))`;
    EXISTS_TAC
     `\k. Cx(sqrt(&2 * &1) * sqrt(&4 * &1) * sqrt(&1 / &2)) /
          Cx(&(2 * 1)) pow 3 *
          vsum {(s:int,t:int,u:int) |
                &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                &(1 * (4 * k + 0))}
               (ternary_fourier (2 * 1)
                 (tunnell_weight 0 1 (&0,&1,&0)))`;
    EXISTS_TAC
     `\k. Cx(sqrt(&2 * &1) * sqrt(&4 * &1) * sqrt(&1 / &2)) /
          Cx(&(8 * 1)) pow 3 *
          vsum {(s:int,t:int,u:int) |
                &4 * s pow 2 + &8 * t pow 2 + &1 * u pow 2 =
                &(1 * (8 * (8 * k + 5)))}
               (ternary_fourier (8 * 1)
                 (\v. tunnell_weight 0 1 (&0,&1,&0) v *
                      tunnell_half_twist 1 v))`] THEN
  REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [CONV_TAC NUM_REDUCE_CONV THEN
     ASM_SIMP_TAC[COMPLEX_ENTIRE; TCU_LEADING_SUMS; TCU_CONST_NZ; ARITH_EQ];
     X_GEN_TAC `z:complex` THEN DISCH_TAC]) THENL
   [MP_TAC(SPECL [`1`; `1`; `(&0:int,&1:int,&0:int)`; `z:complex`]
      TCU_SERIES_S_GEN) THEN
    ASM_SMT_TAC[TCU_HYP_1; TCU_SERIES_THETA; TCU_IM_NEG_INV1];
    ASM_SIMP_TAC[TCU_SERIES_HALF_GEN; TCU_HYP_1; TCU_SERIES_THETA;
      TCU_IM_HALF];
    MP_TAC(SPECL [`0`; `1`; `(&0:int,&1:int,&0:int)`; `z:complex`]
      TCU_SERIES_S_GEN) THEN
    ASM_REWRITE_TAC[LE_0; TCU_HYP_1] THEN
    MP_TAC(SPECL [`1`; `(&0:int,&1:int,&0:int)`; `--inv(z:complex)`]
      TCU_SERIES_THETA) THEN
    ASM_SMT_TAC[TCU_IM_NEG_INV1; TCU_HYP_1; FUN_EQ_THM];
    ASM_SIMP_TAC[TCU_SERIES_HALF_GEN; TCU_HYP_1; TCU_SERIES_THETA;
      TCU_IM_HALF]]);;
