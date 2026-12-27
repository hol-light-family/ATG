(* ========================================================================= *)
(* Beal's conjecture, signature (3,5,5): the local obstructions at 2, 3 and  *)
(* 19, through the norm to the real quadratic subring Z[tau], tau =          *)
(* zeta_5 + 1/zeta_5 = (sqrt 5 - 1)/2.                                       *)
(*                                                                           *)
(* The route: the twist equation of beal_pair_fifth_conditions x y b d u     *)
(* (Beal/beal_pair_fifth_base.ml), an equation in O = Z[zeta_5] (complex     *)
(* numbers), followed by the norm to Z[tau], gives, for some a in Z[tau],    *)
(*     (2 - tau)^d (2 + tau)^u a^3 = x^2 + tau x y + y^2.                    *)
(* It is used with u = 1; the coordinates at 1 and tau are compared and      *)
(* reduced modulo q = 2, 9, 19, where all residues are enumerated. The norm  *)
(* to Z[tau] is a |-> a cnj a = norm a pow 2 and tau is the real number      *)
(* beal_pair_fifth_tau. Statements:                                          *)
(* - BEAL_PAIR_FIFTH_TAU: tau^2 + tau - 1 = 0. _ROOT: zeta + cnj zeta = tau, *)
(*   that is zeta^2 = tau zeta - 1. _TAU_COORDS: 1, tau are independent over *)
(*   the integers. _RING_NORM: norm a pow 2 = A + C tau with integers A, C,  *)
(*   for a in O.                                                             *)
(* - _NORM_CONDITION: the displayed identity over the reals with             *)
(*   a = A + C tau.                                                          *)
(* - _COEFF0, _COEFF1 (d = 0 and d = 1): the two coordinates as equations    *)
(*   of integers. With (A + C tau)^3 = P + Q tau, P =                        *)
(*   beal_pair_fifth_cube_re A C, Q = beal_pair_fifth_cube_im A C:           *)
(*       d = 0:  x^2 + y^2 = 2 P + Q,  x y = P + Q                           *)
(*       d = 1:  x^2 + y^2 = 3 P + Q,  x y = P + 2 Q                         *)
(* - _SMALL, _CK2, _CK9, _CK19: the COMPUTATION items (below).               *)
(* - _APPLY_CHECKED: for d = 0, a prime p (a natural number) that divides q  *)
(*   divides b, if beal_pair_fifth_checked q. _OTHER11: d = 1 is impossible. *)
(*   _OTHER01: for d = 0, the numbers 2, 3 and 19 divide b.                  *)
(*                                                                           *)
(* COMPUTATION.                                                              *)
(* - BEAL_PAIR_FIFTH_SMALL: modulo 2, d = 1: if 5 P + 5 Q = (x + y)^2 and    *)
(*   P + 2 Q = x y then x and y are even. 16 cases (A, C, x, y mod 2).       *)
(* - BEAL_PAIR_FIFTH_CK2, _CK9, _CK19: beal_pair_fifth_checked q for q = 2,  *)
(*   9, 19: if 4 P + 3 Q = (b^3)^2 and P + Q = (b^3 - y) y modulo q then     *)
(*   b^3 = 0 modulo q. Cases (A, C, b mod q, then y for the survivors of the *)
(*   first congruence): 8; 729; 6,859 and 8,208 inner (432 triples reach the *)
(*   loop over y). No certificate is needed: plain enumeration of residues   *)
(*   with operands below 19.                                                 *)
(*                                                                           *)
(* How the COMPUTATION items are proved (by inference; no certificate).      *)
(* Each statement is first reduced to the residues of its variables          *)
(* (BEAL_PAIR_DIVISIBILITY_SMALL_REM, _CHECKED_REM: congruences become       *)
(* equations between remainders, and INT_REM_DOWN_CONV replaces every        *)
(* variable v by v rem q). A statement !v. P(v rem q) follows from P(&0),    *)
(* ..., P(&(q-1)) (BEAL_PAIR_DIVISIBILITY_REM_CASES); the cases are built in *)
(* OCaml and each one is closed by INT_REDUCE_CONV on small numerals (of     *)
(* absolute value at most 5 q^3 = 34,295).                                   *)
(* - BEAL_PAIR_FIFTH_SMALL: the 16 cases (A, C, x, y mod 2), each evaluated  *)
(*   whole.                                                                  *)
(* - beal_pair_fifth_checked q (the function                                 *)
(*   beal_pair_divisibility_checked): tables of facts. For each of the q^2   *)
(*   residues (A, C) the values p = P rem q, r = Q rem q are evaluated       *)
(*   (2 q^2 evaluations); the rest depends on (p,r) only and is proved once  *)
(*   for each value (2, 9, 49 values for q = 2, 9, 19). For a value (p,r)    *)
(*   and each residue b the cube t = b^3 rem q is looked up (q evaluations   *)
(*   in all), and for each pair ((p,r),t) with t <> 0 (2, 18, 294 pairs)     *)
(*   either (4 p + 3 r) rem q <> t^2 rem q (a comparison of two tabulated    *)
(*   numerals) or, for the survivors (0, 0, 24 pairs), the q values of y are *)
(*   run through: (p + r) rem q <> ((t - y) y) rem q.                        *)
(*                                                                           *)
(* The proofs. BEAL_PAIR_FIFTH_ROOT: t = zeta + cnj zeta = 2 cos(2 pi / 5)   *)
(* is positive and satisfies t^2 + t - 1 = 0 (from cnj zeta = zeta^4 and     *)
(* phi(zeta) = 0), so 2 t + 1 = sqrt 5. _TAU_COORDS: (2 m + n)^2 = 5 n^2     *)
(* for m = a - a', n = c' - c, and x^2 = 5 y^2 has only the solution y = 0   *)
(* in integers (descent by 5: BEAL_PAIR_DIVISIBILITY_SQ5_ALL). _RING_NORM:   *)
(* from the coordinates of a in the power basis                              *)
(* (BEAL_PAIR_FIFTH_RING_COORDS), with A and C explicit.                     *)
(* _NORM_CONDITION: the square of the complex norm of both sides of the      *)
(* twist equation. _COEFF0 and _COEFF1 follow from _NORM_CONDITION,          *)
(* _TAU_COORDS and BEAL_PAIR_FIFTH_TAU; _APPLY_CHECKED, _OTHER11, _OTHER01   *)
(* from the COMPUTATION items.                                               *)
(* Used from Beal/beal_pair_fifth_ring.ml: BEAL_PAIR_FIFTH_ZETA_POW5,        *)
(* _ZETA_PHI, _ZETA_CNJ, _RING_COORDS_LEMMA.                                 *)
(*                                                                           *)
(* Used in Beal/beal_pair_fifth.ml (BEAL_PAIR_FIFTH_LOWER).                  *)
(* Priority: num (integer and real variables are annotated).                 *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_fifth_base.ml";;
needs "Beal/beal_pair_fifth_ring.ml";;

prioritize_real();;
prioritize_num();;

let beal_pair_fifth_tau = new_definition
 `beal_pair_fifth_tau = (sqrt(&5) - &1) / &2`;;

let beal_pair_fifth_cube_re = new_definition
 `beal_pair_fifth_cube_re (A:int) (C:int) =
        A pow 3 + &3 * A * C pow 2 - C pow 3`;;

let beal_pair_fifth_cube_im = new_definition
 `beal_pair_fifth_cube_im (A:int) (C:int) =
        &3 * A pow 2 * C - &3 * A * C pow 2 + &2 * C pow 3`;;

let beal_pair_fifth_checked = new_definition
 `beal_pair_fifth_checked (q:num) <=>
        !(A:int) (C:int) (b:int) (y:int).
            (&2 * beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C +
             &2 * (beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C) ==
             (b pow 3) pow 2) (mod &q) /\
            (beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C ==
             (b pow 3 - y) * y) (mod &q)
            ==> (b pow 3 == &0) (mod &q)`;;

(* ------------------------------------------------------------------------- *)
(* The real quadratic subring: tau, coordinates, the norm from O.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_TAU = prove
 (`beal_pair_fifth_tau pow 2 + beal_pair_fifth_tau - &1 = &0`,
  REWRITE_TAC[beal_pair_fifth_tau] THEN
  ASM_SMT_TAC[SQRT_POW_2]);;

let BEAL_PAIR_FIFTH_ROOT = prove
 (`beal_pair_fifth_zeta + cnj beal_pair_fifth_zeta = Cx beal_pair_fifth_tau`,
  SUBGOAL_THEN `Re beal_pair_fifth_zeta = cos(&2 * pi / &5)` ASSUME_TAC THENL
   [REWRITE_TAC[beal_pair_fifth_zeta; RE_CEXP; complex_div; GSYM CX_INV;
      RE_MUL_CX; IM_MUL_CX; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0;
      REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_LID; real_div; GSYM REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&2 * Re beal_pair_fifth_zeta) pow 2 + &2 * Re beal_pair_fifth_zeta - &1 =
    &0`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM CX_INJ] THEN
    REWRITE_TAC[CX_ADD; CX_SUB; CX_POW; GSYM(CONJUNCT1 COMPLEX_ADD_CNJ);
      BEAL_PAIR_FIFTH_ZETA_CNJ] THEN
    MP_TAC BEAL_PAIR_FIFTH_ZETA_PHI THEN MP_TAC BEAL_PAIR_FIFTH_ZETA_POW5 THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ADD_CNJ; CX_INJ; beal_pair_fifth_tau] THEN
  SUBGOAL_THEN `sqrt(&5) = &2 * (&2 * Re beal_pair_fifth_zeta) + &1`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SQRT_UNIQUE; COS_POS_PI; PI_POS];
    REAL_ARITH_TAC]);;

(* The square root of 5 is irrational: descent by the prime 5.               *)

let BEAL_PAIR_DIVISIBILITY_SQ5 = prove
 (`!k (x:int) (y:int). abs y < &k /\ x pow 2 = &5 * y pow 2 ==> y = &0`,
  INDUCT_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&5:int) divides x` MP_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[INT_PRIME] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&5:int) divides y` MP_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[INT_PRIME] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `(x1:int) pow 2` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:int` SUBST_ALL_TAC) THEN
  ASM_SMT_TAC[INT_OF_NUM_SUC]);;

let BEAL_PAIR_DIVISIBILITY_SQ5_ALL = prove
 (`!(x:int) (y:int). x pow 2 = &5 * y pow 2 ==> y = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. abs(y:int) + &1 = &k` (X_CHOOSE_TAC `k:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PAIR_DIVISIBILITY_SQ5 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `x:int`] THEN ASM_SMT_TAC[]);;

let BEAL_PAIR_FIFTH_TAU_COORDS = prove
 (`!(a:int) (c:int) (a':int) (c':int).
        real_of_int a + real_of_int c * beal_pair_fifth_tau =
        real_of_int a' + real_of_int c' * beal_pair_fifth_tau
        ==> a = a' /\ c = c'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c' - c:int = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PAIR_DIVISIBILITY_SQ5_ALL THEN
    EXISTS_TAC `&2 * (a - a') + (c' - c):int` THEN
    REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_add_th; int_sub_th;
                int_of_num_th] THEN
    POP_ASSUM MP_TAC THEN MP_TAC BEAL_PAIR_FIFTH_TAU THEN
    SPEC_TAC(`beal_pair_fifth_tau`,`t:real`) THEN GEN_TAC THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[int_eq]);;

let BEAL_PAIR_FIFTH_RING_NORM = prove
 (`!a. a IN ring_carrier beal_pair_fifth_ring
       ==> ?(A:int) (C:int).
              norm a pow 2 =
              real_of_int A + real_of_int C * beal_pair_fifth_tau`,
  GEN_TAC THEN REWRITE_TAC[BEAL_PAIR_FIFTH_RING_COORDS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:int` (X_CHOOSE_THEN `a1:int`
   (X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `a3:int` SUBST1_TAC)))) THEN
  EXISTS_TAC `a0 pow 2 + a1 pow 2 + a2 pow 2 + a3 pow 2 -
              a0 * a2 - a0 * a3 - a1 * a3:int` THEN
  EXISTS_TAC `a0 * a1 + a1 * a2 + a2 * a3 -
              a0 * a2 - a0 * a3 - a1 * a3:int` THEN
  GEN_REWRITE_TAC I [GSYM CX_INJ] THEN
  REWRITE_TAC[CX_POW; COMPLEX_NORM_POW_2; CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX;
    BEAL_PAIR_FIFTH_ZETA_CNJ; int_add_th; int_sub_th; int_mul_th; int_pow_th;
    CX_ADD; CX_SUB; CX_MUL; GSYM BEAL_PAIR_FIFTH_ROOT] THEN
  MP_TAC BEAL_PAIR_FIFTH_ZETA_PHI THEN MP_TAC BEAL_PAIR_FIFTH_ZETA_POW5 THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`Cx(real_of_int a0)`,`x0:complex`; `Cx(real_of_int a1)`,`x1:complex`;
    `Cx(real_of_int a2)`,`x2:complex`; `Cx(real_of_int a3)`,`x3:complex`;
    `beal_pair_fifth_zeta`,`z:complex`] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The norm condition and its two coordinates.                               *)
(* ------------------------------------------------------------------------- *)

(* The norms of zeta - 1, 1 + zeta and x + zeta y.                           *)

let BEAL_PAIR_DIVISIBILITY_NORMS = prove
 (`norm(beal_pair_fifth_zeta - Cx(&1)) pow 2 = &2 - beal_pair_fifth_tau /\
   norm(Cx(&1) + beal_pair_fifth_zeta) pow 2 = &2 + beal_pair_fifth_tau /\
   (!x y. norm(Cx x + beal_pair_fifth_zeta * Cx y) pow 2 =
          x pow 2 + beal_pair_fifth_tau * x * y + y pow 2)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM CX_INJ] THEN
  REWRITE_TAC[CX_POW; COMPLEX_NORM_POW_2; CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_CX;
    BEAL_PAIR_FIFTH_ZETA_CNJ; CX_ADD; CX_SUB; CX_MUL;
    GSYM BEAL_PAIR_FIFTH_ROOT] THEN
  MP_TAC BEAL_PAIR_FIFTH_ZETA_PHI THEN MP_TAC BEAL_PAIR_FIFTH_ZETA_POW5 THEN
  CONV_TAC COMPLEX_RING);;

let BEAL_PAIR_DIVISIBILITY_POW_SWAP = prove
 (`!(x:real) m. (x pow m) pow 2 = (x pow 2) pow m`,
  ASM_SMT_TAC[REAL_POW_POW]);;

let BEAL_PAIR_FIFTH_NORM_CONDITION = prove
 (`!(x:int) (y:int) (b:int) d.
        beal_pair_fifth_conditions x y b d 1
        ==> ?(A:int) (C:int).
               (&2 - beal_pair_fifth_tau) pow d * (&2 + beal_pair_fifth_tau) *
               (real_of_int A + real_of_int C * beal_pair_fifth_tau) pow 3 =
               real_of_int x pow 2 +
               beal_pair_fifth_tau * real_of_int x * real_of_int y +
               real_of_int y pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pair_fifth_conditions] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_RING_NORM; COMPLEX_NORM_MUL;
    COMPLEX_NORM_POW; REAL_POW_MUL; BEAL_PAIR_DIVISIBILITY_POW_SWAP;
    BEAL_PAIR_DIVISIBILITY_NORMS]);;

let BEAL_PAIR_FIFTH_COEFF0 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 0 1
        ==> ?(A:int) (C:int).
               x pow 2 + y pow 2 =
               &2 * beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C /\
               x * y =
               beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_NORM_CONDITION) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PAIR_FIFTH_TAU_COORDS THEN
  REWRITE_TAC[beal_pair_fifth_cube_re; beal_pair_fifth_cube_im; int_add_th;
              int_mul_th; int_pow_th; int_sub_th; int_of_num_th] THEN
  POP_ASSUM MP_TAC THEN MP_TAC BEAL_PAIR_FIFTH_TAU THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  SPEC_TAC(`beal_pair_fifth_tau`,`t:real`) THEN GEN_TAC THEN
  CONV_TAC REAL_RING);;

let BEAL_PAIR_FIFTH_COEFF1 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 1 1
        ==> ?(A:int) (C:int).
               x pow 2 + y pow 2 =
               &3 * beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C /\
               x * y =
               beal_pair_fifth_cube_re A C +
               &2 * beal_pair_fifth_cube_im A C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_NORM_CONDITION) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PAIR_FIFTH_TAU_COORDS THEN
  REWRITE_TAC[beal_pair_fifth_cube_re; beal_pair_fifth_cube_im; int_add_th;
              int_mul_th; int_pow_th; int_sub_th; int_of_num_th] THEN
  POP_ASSUM MP_TAC THEN MP_TAC BEAL_PAIR_FIFTH_TAU THEN
  REWRITE_TAC[REAL_POW_1] THEN
  SPEC_TAC(`beal_pair_fifth_tau`,`t:real`) THEN GEN_TAC THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* COMPUTATION.                                                              *)
(* Tools: reduction to residues and enumeration of the residues.             *)
(* ------------------------------------------------------------------------- *)

(* A property of all residues modulo q holds for every x rem &q.             *)

let BEAL_PAIR_DIVISIBILITY_REM_CASES = prove
 (`!q (P:int->bool).
        ~(q = 0) /\ (!n. n < q ==> P(&n)) ==> !x:int. P(x rem &q)`,
  ASM_SMT_TAC[INT_OF_NUM_EXISTS]);;

(* The two statements in terms of the residues of their variables.           *)

let BEAL_PAIR_DIVISIBILITY_SMALL_REM = prove
 (`(!(A:int) (C:int) (x:int) (y:int).
        (&3 * beal_pair_fifth_cube_re (A rem &2) (C rem &2) +
         beal_pair_fifth_cube_im (A rem &2) (C rem &2) +
         &2 * (beal_pair_fifth_cube_re (A rem &2) (C rem &2) +
               &2 * beal_pair_fifth_cube_im (A rem &2) (C rem &2))) rem &2 =
        ((x rem &2 + y rem &2) pow 2) rem &2 /\
        (beal_pair_fifth_cube_re (A rem &2) (C rem &2) +
         &2 * beal_pair_fifth_cube_im (A rem &2) (C rem &2)) rem &2 =
        (x rem &2 * y rem &2) rem &2
        ==> x rem &2 = &0 /\ y rem &2 = &0)
   ==> !(A:int) (C:int) (x:int) (y:int).
        (&3 * beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C +
         &2 * (beal_pair_fifth_cube_re A C +
               &2 * beal_pair_fifth_cube_im A C) ==
         (x + y) pow 2) (mod &2) /\
        (beal_pair_fifth_cube_re A C + &2 * beal_pair_fifth_cube_im A C ==
         x * y) (mod &2)
        ==> &2 divides x /\ &2 divides y`,
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:int`; `C:int`; `x:int`; `y:int`]) THEN
  REWRITE_TAC[beal_pair_fifth_cube_re; beal_pair_fifth_cube_im; GSYM INT_REM_EQ;
    GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let BEAL_PAIR_DIVISIBILITY_CHECKED_REM = prove
 (`!q. (!(A:int) (C:int) (b:int) (y:int).
           (&2 * beal_pair_fifth_cube_re (A rem &q) (C rem &q) rem &q +
            beal_pair_fifth_cube_im (A rem &q) (C rem &q) rem &q +
            &2 * (beal_pair_fifth_cube_re (A rem &q) (C rem &q) rem &q +
                  beal_pair_fifth_cube_im (A rem &q) (C rem &q) rem &q)) rem
           &q =
           (((b rem &q) pow 3 rem &q) pow 2) rem &q /\
           (beal_pair_fifth_cube_re (A rem &q) (C rem &q) rem &q +
            beal_pair_fifth_cube_im (A rem &q) (C rem &q) rem &q) rem &q =
           (((b rem &q) pow 3 rem &q - y rem &q) * y rem &q) rem &q
           ==> (b rem &q) pow 3 rem &q = &0)
       ==> beal_pair_fifth_checked q`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_pair_fifth_checked] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:int`; `C:int`; `b:int`; `y:int`]) THEN
  REWRITE_TAC[beal_pair_fifth_cube_re; beal_pair_fifth_cube_im; GSYM INT_REM_EQ;
    INT_REM_ZERO] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

(* The integer numeral &n, the value n of a theorem |- t = &n, and the term  *)
(* x rem &q.                                                                 *)

let beal_pair_divisibility_int n = mk_intconst(Num.num_of_int n);;

let beal_pair_divisibility_value th =
  Num.int_of_num(dest_intconst(rand(concl th)));;

let beal_pair_divisibility_rem =
  let rem_tm = `(rem):int->int->int` in
  fun q -> let qtm = beal_pair_divisibility_int q in
           fun x -> mk_binop rem_tm x qtm;;

(* |- !P. P(&0) /\ ... /\ P(&(q-1)) ==> !x. P(x rem &q), for 0 < q.          *)

let beal_pair_divisibility_cases q =
  let th = SPEC (mk_small_numeral q) BEAL_PAIR_DIVISIBILITY_REM_CASES in
  REWRITE_RULE[]
   (CONV_RULE(BINDER_CONV(LAND_CONV
     (LAND_CONV NUM_REDUCE_CONV THENC RAND_CONV EXPAND_CASES_CONV))) th);;

(* From the case lemma cth for q, a term body with the free variable v and   *)
(* leaf r = |- body[&r/v] for r = 0, ..., q-1: |- !v. body[v rem &q/v].      *)

let beal_pair_divisibility_split cth q v body leaf =
  let th = BETA_RULE(SPEC (mk_abs(v,body)) cth) in
  GEN v (SPEC v (MP th (end_itlist CONJ (map leaf (0--(q-1))))));;

(* From |- x_i = c_i, variables v_i and |- tmpl[c_i/v_i]: |- tmpl[x_i/v_i].  *)

let beal_pair_divisibility_back =
  let rec lbeta tm =
    if is_abs(rator tm) then BETA_CONV tm
    else (RATOR_CONV lbeta THENC BETA_CONV) tm in
  fun eqs tmpl th ->
    let abs = list_mk_abs(map snd eqs,tmpl) in
    let th1 = rev_itlist (fun (eq,_) acc -> MK_COMB(acc,eq)) eqs (REFL abs) in
    EQ_MP (SYM(CONV_RULE(BINOP_CONV lbeta) th1)) th;;

(* Plain enumeration: |- !vs. body[v rem &q/v, v in vs], every one of the    *)
(* q^(length vs) cases body[numerals] being proved by conv (giving T).       *)

let rec beal_pair_divisibility_enum cth q conv vs body =
  match vs with
    [] -> EQT_ELIM(conv body)
  | v::rest ->
      let mk_rem = beal_pair_divisibility_rem q in
      let body' =
        list_mk_forall(rest,vsubst (map (fun w -> mk_rem w,w) rest) body) in
      beal_pair_divisibility_split cth q v body'
       (fun r -> beal_pair_divisibility_enum cth q conv rest
                  (vsubst [beal_pair_divisibility_int r,v] body));;

(* The same as a tactic, for a goal !x1 ... xk. body in which every xi       *)
(* occurs only inside xi rem &q.                                             *)

let (BEAL_PAIR_DIVISIBILITY_ENUM_TAC:int->conv->tactic) =
  fun q conv (asl,w) ->
    let avs,body = strip_forall w in
    let mk_rem = beal_pair_divisibility_rem q in
    let vs = map (fun v -> mk_var(fst(dest_var v)^"'",type_of v)) avs in
    let body' = subst (map2 (fun v x -> v,mk_rem x) vs avs) body in
    if subtract (frees body') vs <> []
    then failwith "BEAL_PAIR_DIVISIBILITY_ENUM_TAC" else
    ACCEPT_TAC(beal_pair_divisibility_enum
      (beal_pair_divisibility_cases q) q conv vs body') (asl,w);;

(* |- beal_pair_fifth_checked q by tables of facts (see the header): the     *)
(* residues a, c of A, C give p = P rem q and r = Q rem q; the residue bb    *)
(* of b gives t = bb pow 3 rem q; the rest is proved once for each (p,r),    *)
(* each ((p,r),t) and, for the survivors of the first congruence, each       *)
(* residue yy of y.                                                          *)

let beal_pair_divisibility_checked q =
  let mki = beal_pair_divisibility_int
  and value = beal_pair_divisibility_value
  and back = beal_pair_divisibility_back
  and mk_rem = beal_pair_divisibility_rem q in
  let split = beal_pair_divisibility_split (beal_pair_divisibility_cases q) q
  and red = SPEC (mk_small_numeral q) BEAL_PAIR_DIVISIBILITY_CHECKED_REM in
  let memo f =
    let tbl = Hashtbl.create 97 in
    fun x -> try Hashtbl.find tbl x with Not_found ->
             let y = f x in (Hashtbl.add tbl x y; y) in
  let va = `a:int` and vc = `c:int` and vb = `bb:int` and vy = `yy:int`
  and vp = `p:int` and vr = `r:int` and vt = `t:int`
  and pa = `pa:bool` and pb = `pb:bool` and pc = `pc:bool`
  and eq_tm = `(=):int->int->bool` and false_tm = `F` in
  let pth1 = TAUT `(pa <=> F) ==> pa /\ pb ==> pc`
  and pth2 = TAUT `(pb <=> F) ==> pa /\ pb ==> pc` in
  (* body1: the statement in the residues a, c, bb, yy; body2: the same in *)
  (* p = P rem q, r = Q rem q (see the header), t = bb pow 3 rem q, yy     *)
  let avs,body0 = strip_forall(lhand(concl red)) in
  let body1 = subst (map2 (fun v x -> v,mk_rem x) [va;vc;vb;vy] avs) body0 in
  let tP = mk_rem(list_mk_comb(`beal_pair_fifth_cube_re`,[va;vc]))
  and tR = mk_rem(list_mk_comb(`beal_pair_fifth_cube_im`,[va;vc]))
  and tT = mk_rem(mk_binop `(pow):int->num->int` vb `3`) in
  let body2 = subst [vp,tP; vr,tR; vt,tT] body1 in
  let ante,cl = dest_imp body2 in
  let h1,h2 = dest_conj ante in
  let lhs1,rhs1 = dest_eq h1 and lhs2,rhs2 = dest_eq h2 in
  if not (subtract (frees body1) [va;vc;vb;vy] = [] &&
          subtract (frees lhs1) [vp;vr] = [] && frees rhs1 = [vt] &&
          subtract (frees lhs2) [vp;vr] = [] &&
          subtract (frees rhs2) [vt;vy] = [] && frees cl = [vt])
  then failwith "beal_pair_divisibility_checked: shape" else
  (* tables of values, each one evaluation of a closed term *)
  let evP = fun (ra,rc) ->
    (LAND_CONV(REWR_CONV beal_pair_fifth_cube_re) THENC INT_REDUCE_CONV)
    (vsubst [mki ra,va; mki rc,vc] tP)
  and evR = fun (ra,rc) ->
    (LAND_CONV(REWR_CONV beal_pair_fifth_cube_im) THENC INT_REDUCE_CONV)
    (vsubst [mki ra,va; mki rc,vc] tR)
  and evT = memo(fun rb -> INT_REDUCE_CONV(vsubst [mki rb,vb] tT))
  and evU = memo(fun (p,r) ->
    INT_REDUCE_CONV(vsubst [mki p,vp; mki r,vr] lhs1))
  and evV = memo(fun (p,r) ->
    INT_REDUCE_CONV(vsubst [mki p,vp; mki r,vr] lhs2))
  and evS = memo(fun t -> INT_REDUCE_CONV(vsubst [mki t,vt] rhs1))
  and evW = memo(fun (t,ry) ->
    INT_REDUCE_CONV(vsubst [mki t,vt; mki ry,vy] rhs2)) in
  (* |- x = &m and |- y = &n with m <> n give |- x = y <=> F *)
  let differ th1 th2 =
    let th = MK_COMB(AP_TERM eq_tm th1,th2) in
    let th' = TRANS th (INT_EQ_CONV(rand(concl th))) in
    if rand(concl th') = false_tm then th'
    else failwith "beal_pair_divisibility_checked: the check fails" in
  let yrem = mk_rem vy in
  (* |- !yy. body2[&p,&r,&t,yy rem q] *)
  let kt = memo(fun (p,r,t) ->
    let inst = [mki p,vp; mki r,vr; mki t,vt] in
    let h1' = vsubst inst h1 and h2' = vsubst inst h2
    and cl' = vsubst inst cl in
    if t = 0 then
      GEN vy (DISCH (mk_conj(h1',vsubst [yrem,vy] h2')) (REFL(rand cl')))
    else
      let thU = evU(p,r) and thS = evS t in
      if value thU <> value thS then
        GEN vy (MP (INST [h1',pa; vsubst [yrem,vy] h2',pb; cl',pc] pth1)
                   (differ thU thS))
      else
        let thV = evV(p,r) in
        split vy (mk_imp(mk_conj(h1',h2'),cl'))
         (fun ry -> MP (INST [h1',pa; vsubst [mki ry,vy] h2',pb; cl',pc] pth2)
                       (differ thV (evW(t,ry))))) in
  (* |- !bb yy. body2[&p,&r,(bb rem q) pow 3 rem q,yy rem q] *)
  let tmplPR =
    list_mk_forall([vb;vy],
                   vsubst [vsubst [mk_rem vb,vb] tT,vt; yrem,vy] body2) in
  let kk = memo(fun (p,r) ->
    let tmplT =
      mk_forall(vy,vsubst [yrem,vy; mki p,vp; mki r,vr] body2) in
    split vb (vsubst [tT,vt] tmplT)
     (fun rb -> let thT = evT rb in
                back [thT,vt] tmplT (kt(p,r,value thT)))) in
  (* the residues a, c *)
  let leaf ra rc =
    let thP = evP(ra,rc) and thR = evR(ra,rc) in
    back [thP,vp; thR,vr] tmplPR (kk(value thP,value thR)) in
  let bodyC =
    list_mk_forall([vb;vy],vsubst [mk_rem vb,vb; yrem,vy] body1) in
  let bodyA = mk_forall(vc,vsubst [mk_rem vc,vc] bodyC) in
  MP red (split va bodyA
           (fun ra -> split vc (vsubst [mki ra,va] bodyC) (leaf ra)));;

(* ------------------------------------------------------------------------- *)
(* The four enumerations.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_SMALL = prove
 (`!(A:int) (C:int) (x:int) (y:int).
        (&3 * beal_pair_fifth_cube_re A C + beal_pair_fifth_cube_im A C +
         &2 * (beal_pair_fifth_cube_re A C +
               &2 * beal_pair_fifth_cube_im A C) ==
         (x + y) pow 2) (mod &2) /\
        (beal_pair_fifth_cube_re A C + &2 * beal_pair_fifth_cube_im A C ==
         x * y) (mod &2)
        ==> &2 divides x /\ &2 divides y`,
  MATCH_MP_TAC BEAL_PAIR_DIVISIBILITY_SMALL_REM THEN
  BEAL_PAIR_DIVISIBILITY_ENUM_TAC 2
   (REWRITE_CONV[beal_pair_fifth_cube_re; beal_pair_fifth_cube_im] THENC
    INT_REDUCE_CONV THENC REWRITE_CONV[]));;

let BEAL_PAIR_FIFTH_CK2 = prove
 (`beal_pair_fifth_checked 2`,
  ACCEPT_TAC(beal_pair_divisibility_checked 2));;

let BEAL_PAIR_FIFTH_CK9 = prove
 (`beal_pair_fifth_checked 9`,
  ACCEPT_TAC(beal_pair_divisibility_checked 9));;

let BEAL_PAIR_FIFTH_CK19 = prove
 (`beal_pair_fifth_checked 19`,
  ACCEPT_TAC(beal_pair_divisibility_checked 19));;

(* ------------------------------------------------------------------------- *)
(* The obstructions at 2, 3 and 19.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_APPLY_CHECKED = prove
 (`!(x:int) (y:int) (b:int) p q.
        beal_pair_fifth_conditions x y b 0 1 /\
        prime p /\ p divides q /\ beal_pair_fifth_checked q
        ==> &p divides b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_COEFF0) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `C:int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:int`; `C:int`; `b:int`; `y:int`] o
    GEN_REWRITE_RULE I [beal_pair_fifth_checked]) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_pair_fifth_conditions]) THEN
  REWRITE_TAC[INT_POW; INT_MUL_LID] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(MESON[INT_CONG_REFL]
     `a:int = b ==> (a == b) (mod n)`) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_0_DIVIDES] THEN ASM_SMT_TAC[INT_PRIME_DIVPOW; INT_PRIME;
    INT_DIVIDES_TRANS; num_divides]);;

let BEAL_PAIR_FIFTH_OTHER11 = prove
 (`!(x:int) (y:int) (b:int). ~beal_pair_fifth_conditions x y b 1 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_COEFF1) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:int` (X_CHOOSE_THEN `C:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SMALL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pair_fifth_conditions]) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!p x y:int. coprime(x,y) /\ p divides x /\ p divides y
                ==> p divides &1`)) THEN
  REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV);;

let BEAL_PAIR_FIFTH_OTHER01 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 0 1
        ==> &2 divides b /\ &3 divides b /\ &19 divides b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PAIR_FIFTH_APPLY_CHECKED THENL
   [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `2`];
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `9`];
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `19`]] THEN
  ASM_REWRITE_TAC[BEAL_PAIR_FIFTH_CK2; BEAL_PAIR_FIFTH_CK9;
                  BEAL_PAIR_FIFTH_CK19] THEN
  CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;
