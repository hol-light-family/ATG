(* ========================================================================= *)
(* Beal's conjecture, signature (3,3,k): one of the two coordinates A, B of  *)
(* a solution is an n-th power up to powers of 3 and of n.                   *)
(*                                                                           *)
(* The route: with y = -((-1)^e cnj al) the difference al - y is A (e = 0)   *)
(* or B rho (e = 1), and al^n - y^n is the left side of the equation;        *)
(* BEAL_TWOCUBES_FACTOR writes al^n - y^n = (al - y) g with g and al - y     *)
(* generating an ideal that contains n; BEAL_TWOCUBES_PROJECT brings this    *)
(* to the integers (f g = z and a f + b g = n for integers);                 *)
(* BEAL_TWOCUBES_EXTRACT shows that f is D^(n-1) n^i d^n.                    *)
(*                                                                           *)
(* Main results: BEAL_TWOCUBES_FACTOR, BEAL_TWOCUBES_EXTRACT,                *)
(* BEAL_TWOCUBES_PROJECT, BEAL_TWOCUBES_SPARSE.                              *)
(* Lemmas: BEAL_TWOCUBES_FACTOR_GEOM (the geometric sum g of x, y with       *)
(* (x - y) g = x^n - y^n and y g = n y^n modulo x - y, by induction on n),   *)
(* BEAL_TWOCUBES_FACTOR_SHIFT (an integer coprimality step, one line of      *)
(* INTEGER_RULE), BEAL_TWOCUBES_FACTOR_MAXPOW (a nonzero integer is p^i l    *)
(* with p not dividing l, p prime), BEAL_TWOCUBES_FACTOR_CORE                *)
(* (BEAL_TWOCUBES_PROJECT and BEAL_TWOCUBES_EXTRACT combined, for D = 3^e:   *)
(* the proof of BEAL_TWOCUBES_SPARSE after its case split).                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_TWOCUBES_FACTOR is stated for the Eisenstein integers, with        *)
(*   ring_coprime for coprimality (Bezout form: PBEAL_EIS_COPRIME).          *)
(* - BEAL_TWOCUBES_PROJECT: the hypothesis on r (its coordinate at 1 in the  *)
(*   basis 1, zeta is 1) is written r = 1 + v zeta for an integer v.         *)
(* - BEAL_TWOCUBES_EXTRACT: the prime n is a natural number (prime n).       *)
(* - BEAL_TWOCUBES_SPARSE: the absolute value is abs on the integers; the    *)
(*   result is an equation of integers.                                      *)
(*                                                                           *)
(* Proofs. BEAL_TWOCUBES_FACTOR: in the quotient by the ideal (x - y, g)     *)
(* one has x = y, so g = n y^(n-1), and y is a unit; this congruence is      *)
(* used as the explicit identity y g = n y^n + (x - y) h                     *)
(* (BEAL_TWOCUBES_FACTOR_GEOM, without quotient rings and without the        *)
(* truncated exponent n - 1), combined with a Bezout identity of x - y and   *)
(* y^n. BEAL_TWOCUBES_PROJECT: the coordinates of an Eisenstein integer b    *)
(* are the integers u, v with b = u + v zeta (PBEAL_EIS_IN_ZETA,             *)
(* PBEAL_EIS_ZETA_COORDS). BEAL_TWOCUBES_SPARSE: the two cases e = 0 and     *)
(* e = 1 are separated first and share BEAL_TWOCUBES_FACTOR_CORE.            *)
(*                                                                           *)
(* Used in Beal/beal_twocubes_finite.ml (BEAL_TWOCUBES_IMPOSSIBLE).          *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_quartic_descent.ml";;
needs "Beal/beal_twocubes_data.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A difference of n-th powers of coprime elements. First the geometric sum  *)
(* g (defined by recursion on n through its two properties):                 *)
(* (x - y) g = x^n - y^n and y g = n y^n + (x - y) h.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_FACTOR_GEOM = prove
 (`!x y n.
        x IN ring_carrier(imag_quadratic_integers 3) /\
        y IN ring_carrier(imag_quadratic_integers 3)
        ==> ?g h. g IN ring_carrier(imag_quadratic_integers 3) /\
                  h IN ring_carrier(imag_quadratic_integers 3) /\
                  (x - y) * g = x pow n - y pow n /\
                  y * g = Cx(&n) * y pow n + (x - y) * h`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&0)`; `Cx(&0)`] THEN
    REWRITE_TAC[complex_pow] THEN
    REPEAT(CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
    CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM(X_CHOOSE_THEN `g:complex` (X_CHOOSE_THEN `h:complex`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`x * g + (y:complex) pow n`; `Cx(&n) * y pow n + x * h:complex`] THEN
    REPEAT(CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
    REWRITE_TAC[complex_pow; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
     [`(x:complex) pow n`; `(y:complex) pow n`; `Cx(&n)`] THEN
    CONV_TAC COMPLEX_RING]);;

let BEAL_TWOCUBES_FACTOR = prove
 (`!x y n.
        ring_coprime (imag_quadratic_integers 3) (x,y)
        ==> ?g a b.
               g IN ring_carrier(imag_quadratic_integers 3) /\
               a IN ring_carrier(imag_quadratic_integers 3) /\
               b IN ring_carrier(imag_quadratic_integers 3) /\
               (x - y) * g = x pow n - y pow n /\
               a * (x - y) + b * g = Cx(&n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PBEAL_EIS_COPRIME_IN) THEN
  SUBGOAL_THEN
   `ring_coprime (imag_quadratic_integers 3) (x - y,y pow n)`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_coprime (imag_quadratic_integers 3) (x - y,y)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_coprime (imag_quadratic_integers 3) (x,y)` THEN
      REWRITE_TAC[PBEAL_EIS_COPRIME] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:complex` (X_CHOOSE_THEN `t:complex`
        STRIP_ASSUME_TAC) o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`s:complex`; `s + t:complex`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      CONV_TAC COMPLEX_RING;
      ASM_SMT_TAC[PBEAL_EIS_COPRIME_POW; COMPLEX_POW_1]];
    ALL_TAC] THEN
  REWRITE_TAC[PBEAL_EIS_COPRIME] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:complex` (X_CHOOSE_THEN `t:complex`
    STRIP_ASSUME_TAC) o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_FACTOR_GEOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex` (X_CHOOSE_THEN `h:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`g:complex`; `Cx(&n) * s - t * h:complex`; `t * y:complex`] THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [PBEAL_EIS_CARRIER_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`s * (x - y) + t * y pow n = Cx(&1)`;
    `y * g = Cx(&n) * y pow n + (x - y) * h`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
   [`(y:complex) pow n`; `Cx(&n)`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Integers. BEAL_TWOCUBES_FACTOR_MAXPOW is the factorization k = p^i l      *)
(* with l prime to p.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_FACTOR_SHIFT = prove
 (`!(x:int) f g a b n.
        coprime(x,n) /\ a * f + b * g = n /\ x divides f ==> coprime(x,g)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_TWOCUBES_FACTOR_MAXPOW = prove
 (`!p:int. int_prime p
           ==> !k. ~(k = &0) ==> ?i l. ~(p divides l) /\ k = p pow i * l`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
  REWRITE_TAC[INT_ABS_POS] THEN X_GEN_TAC `k:int` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:int) divides k` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_divides]) THEN
    DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:int`) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[INT_PRIME_FACTOR_LT]; ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `l:int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`SUC i`; `l:int`] THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_ASSOC];
    MAP_EVERY EXISTS_TAC [`0`; `k:int`] THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_LID]]);;

let BEAL_TWOCUBES_EXTRACT = prove
 (`!(D:int) (f:int) (g:int) (s:int) (a:int) (b:int) n.
        prime n /\ ODD n /\ ~(D = &0) /\ coprime(D,&n) /\ ~(s = &0) /\
        D divides f /\
        f * g = D pow (n - 1) * s pow n /\
        a * f + b * g = &n
        ==> ?i (d:int). ~(d = &0) /\
                        f = D pow (n - 1) * (&n pow i * d pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(D:int) pow (n - 1) divides f` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!d f g:int. coprime(d,g) /\ d divides f * g ==> d divides f`) THEN
    EXISTS_TAC `g:int` THEN ASM_SIMP_TAC[INT_COPRIME_LPOW;
      BEAL_TWOCUBES_FACTOR_SHIFT] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `k * g:int = s pow n` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_EQ_MUL_LCANCEL; INT_POW_EQ_0; INT_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `&n:int` BEAL_TWOCUBES_FACTOR_MAXPOW) THEN
  ASM_REWRITE_TAC[INT_PRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `k:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `l:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `coprime(l:int,&n)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(l:int,g)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_TWOCUBES_FACTOR_SHIFT THEN
    MAP_EVERY EXISTS_TAC
     [`(D:int) pow (n - 1) * &n pow i * l`; `a:int`; `b:int`; `&n:int`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:int`; `&n pow i * g:int`; `s:int`]
    INT_COPRIME_POW_ODD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_COPRIME_RMUL; INT_COPRIME_RPOW];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_POW_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* From the Eisenstein integers to the integers.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_PROJECT = prove
 (`!r x y n (f:int) (z:int).
        ring_coprime (imag_quadratic_integers 3) (x,y) /\
        (?v:int. r = Cx(&1) + Cx(real_of_int v) * pbeal_zeta) /\
        ~(z = &0) /\
        r * (x - y) = --Cx(real_of_int f) /\
        r * (x pow n - y pow n) = --Cx(real_of_int z)
        ==> ?(g:int) (a:int) (b:int). f * g = z /\ a * f + b * g = &n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `v:int`) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP BEAL_TWOCUBES_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex` (X_CHOOSE_THEN `a0:complex`
   (X_CHOOSE_THEN `b0:complex` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `r * b0 IN ring_carrier(imag_quadratic_integers 3)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN PBEAL_EIS_CARRIER_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`a0 IN ring_carrier(imag_quadratic_integers 3)`;
    `g0 IN ring_carrier(imag_quadratic_integers 3)`] THEN
  REWRITE_TAC[PBEAL_EIS_IN_ZETA; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`gu:int`; `gv:int`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`au:int`; `av:int`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`cu:int`; `cv:int`] THEN DISCH_TAC THEN
  (* the product: f * g0 = z, in coordinates *)
  MP_TAC(SPECL
   [`real_of_int f * real_of_int gu`; `real_of_int f * real_of_int gv`;
    `real_of_int z`; `&0`] PBEAL_EIS_ZETA_COORDS) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`g0 = Cx(real_of_int gu) + Cx(real_of_int gv) * pbeal_zeta`;
      `(x - y) * g0 = (x:complex) pow n - y pow n`;
      `r * (x pow n - y pow n) = --Cx(real_of_int z)`;
      `r * (x - y) = --Cx(real_of_int f)`] THEN
    MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
     [`(x:complex) pow n`; `(y:complex) pow n`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM int_mul_th; GSYM int_of_num_th; GSYM int_eq] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `gv:int = &0` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`gu:int`; `--au:int`; `cu:int`] THEN
  ASM_REWRITE_TAC[] THEN
  (* the ideal identity multiplied by r, in coordinates *)
  MP_TAC(SPECL
   [`--(real_of_int au * real_of_int f) + real_of_int cu * real_of_int gu`;
    `--(real_of_int av * real_of_int f) + real_of_int cv * real_of_int gu`;
    `&n:real`; `real_of_int v * &n`] PBEAL_EIS_ZETA_COORDS) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_ADD; CX_NEG] THEN
    MAP_EVERY UNDISCH_TAC
     [`g0 = Cx(real_of_int gu) + Cx(real_of_int(&0)) * pbeal_zeta`;
      `a0 = Cx(real_of_int au) + Cx(real_of_int av) * pbeal_zeta`;
      `r * b0 = Cx(real_of_int cu) + Cx(real_of_int cv) * pbeal_zeta`;
      `r = Cx(&1) + Cx(real_of_int v) * pbeal_zeta`;
      `a0 * (x - y) + b0 * g0 = Cx(&n)`;
      `r * (x - y) = --Cx(real_of_int f)`] THEN
    REWRITE_TAC[int_of_num_th] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One of the coordinates A, B is an n-th power up to powers of 3 and of n.  *)
(* BEAL_TWOCUBES_FACTOR_CORE is the part of the proof after the choice of    *)
(* y, m and r = rho^e: BEAL_TWOCUBES_PROJECT, then BEAL_TWOCUBES_EXTRACT     *)
(* with D = 3^e, then the cancellation of 3^e and the absolute value.        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_FACTOR_CORE = prove
 (`!n e (m:int) (s:int) x y r.
        prime n /\ 5 <= n /\ ~(s = &0) /\
        ring_coprime (imag_quadratic_integers 3) (x,y) /\
        (?v:int. r = Cx(&1) + Cx(real_of_int v) * pbeal_zeta) /\
        r * (x - y) = --Cx(real_of_int(&3 pow e * m)) /\
        r * (x pow n - y pow n) =
        --Cx(real_of_int((&3 pow e) pow (n - 1) * s pow n))
        ==> ?i d. 0 < d /\
                  abs m = &3 pow (e * (n - 2)) * (&n pow i * &d pow n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`r:complex`; `x:complex`; `y:complex`; `n:num`; `&3 pow e * m:int`;
    `((&3:int) pow e) pow (n - 1) * s pow n`] BEAL_TWOCUBES_PROJECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `a:int`
   (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL
   [`(&3:int) pow e`; `&3 pow e * m:int`; `g:int`; `s:int`; `a:int`; `b:int`;
    `n:num`] BEAL_TWOCUBES_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_ODD];
      REWRITE_TAC[INT_COPRIME_LPOW] THEN DISJ1_TAC THEN
      REWRITE_TAC[GSYM num_coprime] THEN
      MP_TAC(SPECL [`3`; `n:num`] PRIME_COPRIME_EQ) THEN
      MP_TAC(SPECL [`3`; `n:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
      ASM_SMT_TAC[];
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `d0:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `m:int = &3 pow (e * (n - 2)) * (&n pow i * d0 pow n)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL
     [`(&3:int) pow e`; `m:int`;
      `(&3:int) pow (e * (n - 2)) * (&n pow i * d0 pow n)`]
     INT_EQ_MUL_LCANCEL) THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    SUBGOAL_THEN `n - 1 = SUC(n - 2)` SUBST1_TAC THENL
     [UNDISCH_TAC `5 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_POW] THEN REWRITE_TAC[INT_POW_POW; INT_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPEC `abs(d0:int)` INT_OF_NUM_EXISTS) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `k:num`] THEN
  ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  ASM_SMT_TAC[]);;

let BEAL_TWOCUBES_SPARSE = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> ?i d. 0 < d /\
                  abs(if e = 0 then beal_twocubes_a al
                      else beal_twocubes_b al) =
                  &3 pow (e * (n - 2)) * (&n pow i * &d pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_ODD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_twocubes_solution]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_TWOCUBES_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:int` (X_CHOOSE_THEN `cb:int`
   (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
   [(* e = 0: y = -cnj al, al - y = A, r = 1, m = -A *)
    MP_TAC(SPECL
     [`n:num`; `0`; `--ca:int`; `s:int`; `al:complex`; `--cnj al`;
      `Cx(&1)`] BEAL_TWOCUBES_FACTOR_CORE) THEN
    REWRITE_TAC[INT_ABS_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[PBEAL_EIS_COPRIME_NEG] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `&0:int` THEN REWRITE_TAC[int_of_num_th] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[INT_POW; INT_MUL_LID; int_neg_th; CX_NEG] THEN
      UNDISCH_TAC `al + cnj al = Cx(real_of_int ca)` THEN
      CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[COMPLEX_POW_NEG; GSYM NOT_ODD; INT_POW; INT_POW_ONE;
        INT_MUL_LID; int_pow_th; CX_POW] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && free_in `s:int` (concl th))) THEN
      REWRITE_TAC[complex_pow; MULT_CLAUSES; CNJ_POW] THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
       [`(al:complex) pow n`; `cnj al pow n`; `Cx(real_of_int s) pow n`] THEN
      CONV_TAC COMPLEX_RING];
    (* e = 1: y = cnj al, al - y = B rho, r = rho = 1 + 2 zeta, m = B *)
    MATCH_MP_TAC BEAL_TWOCUBES_FACTOR_CORE THEN MAP_EVERY EXISTS_TAC [`s:int`;
      `al:complex`; `cnj al`; `pbeal_rho`] THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
      REPEAT CONJ_TAC THENL
     [EXISTS_TAC `&2:int` THEN
      REWRITE_TAC[int_of_num_th; PBEAL_EIS_RHO_ZETA_ALT] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[INT_POW_1; int_mul_th; int_of_num_th; CX_MUL] THEN
      MP_TAC PBEAL_EIS_RHO_SQUARE THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th; CX_MUL;
                  CX_POW] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && free_in `s:int` (concl th))) THEN
      REWRITE_TAC[COMPLEX_POW_1; MULT_CLAUSES; CNJ_POW] THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
       [`(al:complex) pow n`; `cnj al pow n`; `Cx(real_of_int s) pow n`;
        `Cx(&3) pow (n - 1)`] THEN
      CONV_TAC COMPLEX_RING]]);;
