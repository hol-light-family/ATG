(* ========================================================================= *)
(* Cubes in arithmetic progression: x^3 + y^3 = 2 z^3 has no solution in     *)
(* coprime integers x, y with x distinct from y, (x + y)/2 odd and not       *)
(* divisible by 3.                                                           *)
(*                                                                           *)
(* A special case of the classical impossibility of three distinct cubes in  *)
(* arithmetic progression.                                                   *)
(*                                                                           *)
(* The descent. Call an odd integer a, not divisible by 3, bad if there are  *)
(* x, y, z with x distinct from y, coprime(x,y), x + y = 2 a and             *)
(* x^3 + y^3 = 2 z^3. With b = x - a (so x = a + b, y = a - b, b even and    *)
(* nonzero, coprime to a) the equation reads a (a^2 + 3 b^2) = z^3 with      *)
(* coprime factors, so a = s^3 and a^2 + 3 b^2 = n^3. In the Eisenstein      *)
(* integers a^2 + 3 b^2 is the norm of al = a + b sqrt(-3), which is coprime *)
(* to its conjugate, hence al is a unit times a cube, and the parity of the  *)
(* coordinates of al leaves only the units 1 and -1: al = (u + v sqrt(-3))^3 *)
(* with integers u, v (PBEAL_AP_PARAM), that is a = u (u + 3 v) (u - 3 v)    *)
(* and b = 3 v (u^2 - v^2). The three factors of a = s^3 are pairwise        *)
(* coprime, so u = z'^3, u + 3 v = x'^3, u - 3 v = y'^3, and                 *)
(* x'^3 + y'^3 = 2 z'^3 makes a' = (x' + y')/2 bad with |a'| < |a|           *)
(* (PBEAL_AP_STEP). Hence there is no bad integer (PBEAL_AP_DESCENT).        *)
(*                                                                           *)
(* Main result: PBEAL_AP_DESCENT; also                                       *)
(* PBEAL_AP_INT_COPRIME_CUBE (coprime integer factors of a cube are cubes)   *)
(* and PBEAL_AP_PARAM (a^2 + 3 b^2 = n^3 with a odd, b even, 3 not dividing  *)
(* a, coprime(a,b) gives a = u (u + 3 v) (u - 3 v) and                       *)
(* b = 3 v (u^2 - v^2) with coprime u, v).                                   *)
(*                                                                           *)
(* Encoding and proofs. The Eisenstein integers are imag_quadratic_integers  *)
(* 3 of Baker/flt3.ml in the basis 1, r with r = quad_omega 3 = (1 +         *)
(* sqrt(-3))/2, r^2 = r - 1; an element is written Cx(real_of_int p) +       *)
(* Cx(real_of_int q) * r with integers p, q, and all computations with       *)
(* coordinates are done over the integers. The element of the descent is al  *)
(* = (a - b) + 2 b r, and its coprimality with the conjugate comes from al + *)
(* cnj al = 2 a, al * cnj al = n^3 and coprime(2 a,n) over the integers      *)
(* (FLT3_COPRIME_COMB, FLT3_INT_COPRIME). Neither Beal/pbeal_eisenstein.ml   *)
(* nor Beal/pbeal_twocube.ml is used. The integer facts on the primes 2 and  *)
(* 3 come from INT_PRIME_COPRIME_EQ, from the parity rules                   *)
(* INT_2_DIVIDES_ADD, INT_2_DIVIDES_MUL, INT_2_DIVIDES_POW and from residues *)
(* modulo 3 (PBEAL_AP_INT_MOD3_CASES); the six units (PBEAL_AP_UNIT_FORM)    *)
(* are INT_QUADRATIC_FORM_EQ_1 and coprime factors of a cube come from       *)
(* INT_COPRIME_POW_ODD, both of Library/integer.ml. INTEGER_RULE fails (with *)
(* the failure find) on most divisibility statements with the numerals 2 or  *)
(* 3 as moduli, so such facts are proved with a variable in place of the     *)
(* numeral and then instantiated.                                            *)
(*                                                                           *)
(* Priority: int (set below; the file ends by restoring real, num).          *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

prioritize_real();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Integers modulo 2 and 3.                                                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_INT_ODD_CASES = prove
 (`!x:int. ~(&2 divides x) ==> ?k. x = &2 * k + &1`,
  ASM_SMT_TAC[INT_REM_2_DIVIDES]);;

let PBEAL_AP_INT_MOD3_CASES = prove
 (`!x:int. ~(&3 divides x) ==> ?k. x = &3 * k + &1 \/ x = &3 * k - &1`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x rem &3 = &1` THENL
   [EXISTS_TAC `x div &3`; EXISTS_TAC `x div &3 + &1`] THEN
  ASM_SMT_TAC[]);;

let PBEAL_AP_INT_ODD_COPRIME = prove
 (`!x:int. ~(&2 divides x) ==> coprime(x,&2)`,
  MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2; INT_COPRIME_SYM]);;

let PBEAL_AP_INT_NOT3_COPRIME = prove
 (`!x:int. ~(&3 divides x) ==> coprime(x,&3)`,
  MESON_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; PRIME_CONV `prime 3`;
            INT_COPRIME_SYM]);;

let PBEAL_AP_INT_NOT_DIVIDES_SMALL = prove
 (`~((&2:int) divides &1) /\ ~((&3:int) divides &1) /\
   ~((&3:int) divides &2)`,
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

let PBEAL_AP_INT_COPRIME_3_2 = prove
 (`coprime(&3:int,&2)`,
  REWRITE_TAC[int_coprime] THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `-- &1:int`] THEN INT_ARITH_TAC);;

let PBEAL_AP_INT_CUBE_MOD3 = prove
 (`!x:int. &3 divides (x pow 3 - x)`,
  GEN_TAC THEN ASM_CASES_TAC `(&3:int) divides x` THENL
   [POP_ASSUM MP_TAC THEN SPEC_TAC(`&3:int`,`t:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC o
    MATCH_MP PBEAL_AP_INT_MOD3_CASES) THEN
  REWRITE_TAC[int_divides] THENL
   [EXISTS_TAC `k * x * (x + &1):int`; EXISTS_TAC `k * x * (x - &1):int`] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let PBEAL_AP_INT_SQUARE_MOD3 = prove
 (`!x:int. &3 divides x \/ &3 divides (x pow 2 - &1)`,
  GEN_TAC THEN ASM_CASES_TAC `(&3:int) divides x` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP PBEAL_AP_INT_MOD3_CASES) THEN
  SPEC_TAC(`&3:int`,`t:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Coprime integer factors of a cube are cubes.                              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_INT_COPRIME_CUBE = prove
 (`!a b c:int. coprime(a,b) /\ a * b = c pow 3
               ==> ?r s. a = r pow 3 /\ b = s pow 3`,
  MATCH_ACCEPT_TAC(REWRITE_RULE[ARITH] (SPEC `3` INT_COPRIME_POW_ODD)));;

(* ------------------------------------------------------------------------- *)
(* Eisenstein integers in integer coordinates with respect to 1 and          *)
(* r = quad_omega 3: membership, uniqueness, the norm form, and the          *)
(* coordinates of a product (c + d r) (p + q r)^3.                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_EIS_COORDS = prove
 (`!z. z IN ring_carrier(imag_quadratic_integers 3) <=>
       ?p q:int. z = Cx(real_of_int p) + Cx(real_of_int q) * quad_omega 3`,
  ASM_SMT_TAC[FLT3_IN; int_rep; INTEGER_REAL_OF_INT]);;

let PBEAL_AP_EIS_COORDS_EQ = prove
 (`!a b c d:int.
        Cx(real_of_int a) + Cx(real_of_int b) * quad_omega 3 =
        Cx(real_of_int c) + Cx(real_of_int d) * quad_omega 3 <=>
        a = c /\ b = d`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[int_eq] THEN
    MATCH_MP_TAC QUAD_OMEGA_COORDS THEN ASM_SMT_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let PBEAL_AP_EIS_NORM = prove
 (`!c d:int.
        norm(Cx(real_of_int c) + Cx(real_of_int d) * quad_omega 3) pow 2 =
        real_of_int(c pow 2 + c * d + d pow 2)`,
  ASM_SMT_TAC[QUAD_OMEGA_NORM]);;

let PBEAL_AP_EIS_UNIT_CUBE = prove
 (`!c d p q:int.
        (Cx(real_of_int c) + Cx(real_of_int d) * quad_omega 3) *
        (Cx(real_of_int p) + Cx(real_of_int q) * quad_omega 3) pow 3 =
        Cx(real_of_int
            (c * (p pow 3 - &3 * p * q pow 2 - q pow 3) -
             d * (&3 * p * q * (p + q)))) +
        Cx(real_of_int
            (c * (&3 * p * q * (p + q)) +
             d * (p pow 3 - &3 * p * q pow 2 - q pow 3) +
             d * (&3 * p * q * (p + q)))) * quad_omega 3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_pow_th; int_of_num_th;
              CX_ADD; CX_SUB; CX_MUL; CX_POW] THEN
  MP_TAC FLT3_OMEGA_SQUARE THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* If A^2 + A B + B^2 (the norm of al = A + B r) is a cube n^3 and           *)
(* 2 A + B (the trace of al) is coprime to n, then al is coprime to its      *)
(* conjugate, hence a unit c + d r times a cube (p + q r)^3                  *)
(* (FLT3_UNIT_MUL_CUBE, that is UFD_COPRIME_MUL_POW). In coordinates:        *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_EIS_ASSOC_CUBE = prove
 (`!A B n:int.
        coprime(&2 * A + B,n) /\ A pow 2 + A * B + B pow 2 = n pow 3
        ==> ?c d p q.
              c pow 2 + c * d + d pow 2 = &1 /\
              A = c * (p pow 3 - &3 * p * q pow 2 - q pow 3) -
                  d * (&3 * p * q * (p + q)) /\
              B = c * (&3 * p * q * (p + q)) +
                  d * (p pow 3 - &3 * p * q pow 2 - q pow 3) +
                  d * (&3 * p * q * (p + q))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `al = Cx(real_of_int A) + Cx(real_of_int B) * quad_omega 3` THEN
  SUBGOAL_THEN `al IN ring_carrier(imag_quadratic_integers 3)` ASSUME_TAC THENL
   [REWRITE_TAC[PBEAL_AP_EIS_COORDS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `cnj al IN ring_carrier(imag_quadratic_integers 3)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IMAG_QUADRATIC_INTEGERS_CNJ]; ALL_TAC] THEN
  SUBGOAL_THEN `al * cnj al = Cx(real_of_int n) pow 3`
   (LABEL_TAC "norm") THENL
   [ASM_SMT_TAC[COMPLEX_MUL_CNJ; CX_POW; PBEAL_AP_EIS_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(real_of_int(&2 * A + B)) = al + cnj al`
   (LABEL_TAC "trace") THENL
   [EXPAND_TAC "al" THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; QUAD_OMEGA_CNJ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime (imag_quadratic_integers 3) (al,cnj al)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FLT3_COPRIME_COMB THEN
    MAP_EVERY EXISTS_TAC
     [`Cx(real_of_int(&2 * A + B))`; `Cx(real_of_int(n pow 3))`;
      `Cx(&1)`; `Cx(&1)`; `cnj al`; `Cx(&0)`] THEN
    ASM_SIMP_TAC[FLT3_CLOSED] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "trace" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FLT3_INT_COPRIME THEN
      UNDISCH_TAC `coprime(&2 * A + B:int,n)` THEN CONV_TAC INTEGER_RULE;
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[int_pow_th; CX_POW] THEN
      USE_THEN "norm" (SUBST1_TAC o SYM) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`al:complex`; `cnj al`; `Cx(real_of_int n)`; `Cx(&1)`]
    FLT3_UNIT_MUL_CUBE) THEN
  ASM_REWRITE_TAC[FLT3_INT_IN; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FLT3_UNIT_PM THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex` (X_CHOOSE_THEN `t:complex`
    (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)))) THEN
  ASM_SMT_TAC[IMAG_QUADRATIC_INTEGERS_UNIT; PBEAL_AP_EIS_COORDS;
    PBEAL_AP_EIS_NORM; PBEAL_AP_EIS_UNIT_CUBE;
    PBEAL_AP_EIS_COORDS_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The units: c^2 + c d + d^2 = 1 has the six solutions 1, -1, r, -r, r - 1, *)
(* 1 - r. If A is odd and B is even, then A + B r = (c + d r) (P + Q r) with *)
(* Q even forces the unit to be 1 or -1, and -1 is a cube.                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_UNIT_FORM = prove
 (`!c d:int.
        c pow 2 + c * d + d pow 2 = &1
        ==> c = &1 /\ d = &0 \/ c = -- &1 /\ d = &0 \/
            c = &0 /\ d = &1 \/ c = &0 /\ d = -- &1 \/
            c = &1 /\ d = -- &1 \/ c = -- &1 /\ d = &1`,
  REWRITE_TAC[INT_QUADRATIC_FORM_EQ_1]);;

let PBEAL_AP_UNIT_CASES = prove
 (`!A B c d P Q:int.
        ~(&2 divides A) /\ &2 divides B /\ &2 divides Q /\
        c pow 2 + c * d + d pow 2 = &1 /\
        A = c * P - d * Q /\
        B = c * Q + d * P + d * Q
        ==> A = P /\ B = Q \/ A = --P /\ B = --Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `m:int`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`)
     (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP PBEAL_AP_UNIT_FORM) MP_TAC)))) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[NOT_EXISTS_THM] THENL
   [DISCH_THEN(K ALL_TAC) THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(K ALL_TAC) THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `--k:int`) THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `k:int`) THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `k - m:int`) THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `--m - k:int`) THEN ASM_INT_ARITH_TAC]);;

let PBEAL_AP_UNIT_ABSORB = prove
 (`!A B c d p q:int.
        ~(&2 divides A) /\ &2 divides B /\
        c pow 2 + c * d + d pow 2 = &1 /\
        A = c * (p pow 3 - &3 * p * q pow 2 - q pow 3) -
            d * (&3 * p * q * (p + q)) /\
        B = c * (&3 * p * q * (p + q)) +
            d * (p pow 3 - &3 * p * q pow 2 - q pow 3) +
            d * (&3 * p * q * (p + q))
        ==> ?p' q'. A = p' pow 3 - &3 * p' * q' pow 2 - q' pow 3 /\
                    B = &3 * p' * q' * (p' + q')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:int`; `B:int`; `c:int`; `d:int`;
                `(p:int) pow 3 - &3 * p * q pow 2 - q pow 3`;
                `&3 * (p:int) * q * (p + q)`] PBEAL_AP_UNIT_CASES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_ADD];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`p:int`; `q:int`] THEN REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`--p:int`; `--q:int`] THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Rotation: multiplying p + q r by a cube root of unity one gets an         *)
(* element u + v sqrt(-3) = (u - v) + 2 v r with the same cube. So           *)
(* (a - b) + 2 b r = (p + q r)^3 gives a + b sqrt(-3) = (u + v sqrt(-3))^3.  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_ROTATE = prove
 (`!a b p q:int.
        a - b = p pow 3 - &3 * p * q pow 2 - q pow 3 /\
        &2 * b = &3 * p * q * (p + q)
        ==> ?u v. a = u * (u + &3 * v) * (u - &3 * v) /\
                  b = &3 * v * (u pow 2 - v pow 2)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(&2:int) divides q` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:int` SUBST1_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`p + v:int`; `v:int`] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `(&2:int) divides p` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:int` SUBST1_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`--(v + q):int`; `v:int`] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:int` SUBST1_TAC o
    MATCH_MP PBEAL_AP_INT_ODD_CASES) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:int` SUBST1_TAC o
    MATCH_MP PBEAL_AP_INT_ODD_CASES) THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(&2 * j + &1) - (i + j + &1):int`; `--(i + j + &1):int`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The parametrization.                                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_PARAM = prove
 (`!a b n:int.
        ~(&2 divides a) /\ &2 divides b /\ ~(&3 divides a) /\ coprime(a,b) /\
        a pow 2 + &3 * b pow 2 = n pow 3
        ==> ?u v. coprime(u,v) /\
                  a = u * (u + &3 * v) * (u - &3 * v) /\
                  b = &3 * v * (u pow 2 - v pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a - b:int`; `&2 * b:int`; `n:int`]
    PBEAL_AP_EIS_ASSOC_CUBE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b n s t:int.
          coprime(a,t) /\ t divides b /\ coprime(a,s) /\ coprime(a,b) /\
          a pow 2 + s * b pow 2 = n pow 3
          ==> coprime(t * (a - b) + t * b,n)`) THEN
      EXISTS_TAC `&3:int` THEN
      ASM_SIMP_TAC[PBEAL_AP_INT_ODD_COPRIME; PBEAL_AP_INT_NOT3_COPRIME];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int`
   (X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`a - b:int`; `&2 * b:int`; `c:int`; `d:int`; `p:int`; `q:int`]
    PBEAL_AP_UNIT_ABSORB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p':int` (X_CHOOSE_THEN `q':int`
    (MP_TAC o MATCH_MP PBEAL_AP_ROTATE))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `coprime(a:int,b)` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the descent step: the half sum of two odd cubes, its residue   *)
(* modulo 3, and the bound on its absolute value.                            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_ODD_CUBES_SUM = prove
 (`!x y u:int.
        ~(&2 divides x) /\ ~(&2 divides y) /\ ~(&2 divides u) /\
        x pow 3 + y pow 3 = &2 * u
        ==> ?a. x + y = &2 * a /\ ~(&2 divides a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides (x + y)` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_2_DIVIDES_ADD];
    GEN_REWRITE_TAC LAND_CONV [int_divides]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~((&2:int) divides u)` THEN
  SUBGOAL_THEN `u:int = a * (x pow 2 - x * y + y pow 2)` SUBST1_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    SIMP_TAC[INT_2_DIVIDES_MUL; DE_MORGAN_THM]]);;

let PBEAL_AP_SUM_MOD3 = prove
 (`!x y u a:int.
        x pow 3 + y pow 3 = &2 * u /\ x + y = &2 * a /\ ~(&3 divides u)
        ==> ~(&3 divides a)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((&3:int) divides u)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `x:int` PBEAL_AP_INT_CUBE_MOD3) THEN
  MP_TAC(SPEC `y:int` PBEAL_AP_INT_CUBE_MOD3) THEN
  MP_TAC PBEAL_AP_INT_COPRIME_3_2 THEN REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`&2:int`,`s:int`) THEN SPEC_TAC(`&3:int`,`t:int`) THEN
  CONV_TAC INTEGER_RULE);;

let PBEAL_AP_ABS_LT = prove
 (`!a a' x y:int.
        x divides a /\ y divides a /\ ~(a = &0) /\ ~(x = y) /\
        x + y = &2 * a'
        ==> abs a' < abs a`,
  ASM_SMT_TAC[INT_DIVIDES_LE]);;

(* ------------------------------------------------------------------------- *)
(* The descent step, in two halves: from the parametrization                 *)
(* a = u (u + 3 v) (u - 3 v) = s^3 to a smaller bad integer, and from a bad  *)
(* integer to the parametrization.                                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_STEP_CUBES = prove
 (`!a u v s:int.
        ~(&2 divides a) /\ ~(&3 divides a) /\ coprime(u,v) /\ ~(v = &0) /\
        a = u * (u + &3 * v) * (u - &3 * v) /\ a = s pow 3
        ==> ?a' x' y' z'.
              abs a' < abs a /\
              ~(&2 divides a') /\ ~(&3 divides a') /\ ~(x' = y') /\
              coprime(x',y') /\ x' + y' = &2 * a' /\
              x' pow 3 + y' pow 3 = &2 * z' pow 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~((&3:int) divides u) /\ ~((&2:int) divides u) /\
    ~((&2:int) divides (u + &3 * v)) /\ ~((&2:int) divides (u - &3 * v))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGER_RULE
     `!t u w w' a:int.
        a = u * w * w'
        ==> (t divides u ==> t divides a) /\
            (t divides w ==> t divides a) /\
            (t divides w' ==> t divides a)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coprime(u:int,(u + &3 * v) * (u - &3 * v)) /\
    coprime(u + &3 * v:int,u - &3 * v)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!u v s:int. coprime(u,v) /\ coprime(u,s)
                    ==> coprime(u,(u + s * v) * (u - s * v))`) THEN
      ASM_SIMP_TAC[PBEAL_AP_INT_NOT3_COPRIME];
      MATCH_MP_TAC(INTEGER_RULE
       `!x y u v s t:int.
          x + y = t * u /\ x - y = t * (s * v) /\ coprime(x,t) /\
          coprime(u,v) /\ coprime(u,s)
          ==> coprime(x,y)`) THEN
      MAP_EVERY EXISTS_TAC [`u:int`; `v:int`; `&3:int`; `&2:int`] THEN
      ASM_SIMP_TAC[PBEAL_AP_INT_NOT3_COPRIME; PBEAL_AP_INT_ODD_COPRIME] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z' x' y':int. u = z' pow 3 /\ u + &3 * v = x' pow 3 /\
                   u - &3 * v = y' pow 3`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PBEAL_AP_INT_COPRIME_CUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&2:int) divides x') /\ ~((&2:int) divides y')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGER_RULE
     `!t x:int. t divides x ==> t divides x pow 3`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x':int) pow 3 + y' pow 3 = &2 * u` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x':int`; `y':int`; `u:int`] PBEAL_AP_ODD_CUBES_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`a':int`; `x':int`; `y':int`; `z':int`] THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(x':int) divides a /\ y' divides a` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`a:int = u * (u + &3 * v) * (u - &3 * v)`;
      `u + &3 * v:int = x' pow 3`; `u - &3 * v:int = y' pow 3`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_AP_ABS_LT; PBEAL_AP_SUM_MOD3; INT_COPRIME_POW2]);;

let PBEAL_AP_STEP = prove
 (`!a x y z:int.
        ~(&2 divides a) /\ ~(&3 divides a) /\ ~(x = y) /\ coprime(x,y) /\
        x + y = &2 * a /\ x pow 3 + y pow 3 = &2 * z pow 3
        ==> ?a' x' y' z'.
              abs a' < abs a /\
              ~(&2 divides a') /\ ~(&3 divides a') /\ ~(x' = y') /\
              coprime(x',y') /\ x' + y' = &2 * a' /\
              x' pow 3 + y' pow 3 = &2 * z' pow 3`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `b:int = x - a` THEN
  SUBGOAL_THEN `x:int = a + b /\ y = a - b`
   (CONJUNCTS_THEN SUBST_ALL_TAC)
  THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a:int,b)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(a + b:int,a - b)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) divides b` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(CONJUNCT1 PBEAL_AP_INT_NOT_DIVIDES_SMALL) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!t x y:int. coprime(x,y) /\ t divides x /\ t divides y
                  ==> t divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`a + b:int`; `a - b:int`] THEN
    ASM_REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `(a:int) pow 2 + &3 * b pow 2`; `z:int`]
    PBEAL_AP_INT_COPRIME_CUBE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b s:int. coprime(a,b) /\ coprime(a,s)
                    ==> coprime(a,a pow 2 + s * b pow 2)`) THEN
      ASM_SIMP_TAC[PBEAL_AP_INT_NOT3_COPRIME];
      UNDISCH_TAC `(a + b:int) pow 3 + (a - b) pow 3 = &2 * z pow 3` THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int` (X_CHOOSE_THEN `n:int`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL PBEAL_AP_PARAM) THEN
  ASM_SMT_TAC[PBEAL_AP_STEP_CUBES]);;

(* ------------------------------------------------------------------------- *)
(* The descent: there is no bad integer.                                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_AP_DESCENT = prove
 (`!a x y z:int.
        ~(&2 divides a) /\ ~(&3 divides a) /\ ~(x = y) /\ coprime(x,y) /\
        x + y = &2 * a
        ==> ~(x pow 3 + y pow 3 = &2 * z pow 3)`,
  MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
  ASM_SMT_TAC[PBEAL_AP_STEP]);;

prioritize_real();;
prioritize_num();;
