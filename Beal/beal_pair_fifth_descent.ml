(* ========================================================================= *)
(* Beal's conjecture, signature (3,5,5): the descent over the fifth          *)
(* cyclotomic field. For coprime integers x, y with x^5 + y^5 = z^3 there    *)
(* are b, d < 2, u < 3 with beal_pair_fifth_conditions x y b d u.            *)
(*                                                                           *)
(* Notation: z5 = beal_pair_fifth_zeta, O = beal_pair_fifth_ring             *)
(* (Beal/beal_pair_fifth_base.ml; the facts on O are in                      *)
(* Beal/beal_pair_fifth_ring.ml, Beal/beal_pair_fifth_pid.ml and             *)
(* Beal/beal_pair_fifth_units.ml).                                           *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_PAIR_FIFTH_SUM_DESCENT: x + y = 25^d b^3 with d = 1, or d = 0 and  *)
(*   x + y prime to 5. Integers only.                                        *)
(* - _RAMIFIED: in O, x + z5 y = (z5 - 1)^d a with a prime to (z5 - 1)^d     *)
(*   and to 5.                                                               *)
(* - _TWIST_ASSOC: x + z5 y = (z5 - 1)^d v a^3 with a unit v (unique         *)
(*   factorization in O: BEAL_PAIR_FIFTH_RING_UFD of                         *)
(*   Beal/beal_pair_fifth_pid.ml and UFD_COPRIME_MUL_POW of ANT/ufd.ml).     *)
(* - _GENERATOR: a unit g such that every unit is g^m w^3 (from              *)
(*   BEAL_PAIR_FIFTH_RING_UNIT_RANK: t = (t^7)^3 for a tenth root of unity). *)
(* - _ONE_ADD_UNIT, _NONCUBE_31, _NONCUBE: 1 + z5 is a unit; 3 is not a cube *)
(*   modulo 31; 1 + z5 is not the cube of a unit (its image under z5 |-> 2   *)
(*   in Z/31 is 3).                                                          *)
(* - _USE_NONCUBE: every unit is (1 + z5)^u w^3 with u < 3.                  *)
(* - BEAL_PAIR_FIFTH_DESCENT: from _SUM_DESCENT, _TWIST_ASSOC and            *)
(*   _USE_NONCUBE.                                                           *)
(*                                                                           *)
(* COMPUTATION: BEAL_PAIR_FIFTH_NONCUBE_31. Size: 31 residues, proved here   *)
(* by enumeration (reduce i modulo 31, then INT_REDUCE_CONV on the 31        *)
(* cases).                                                                   *)
(*                                                                           *)
(* Lemmas (prefix BEAL_PAIR_FIFTH_DESCENT_).                                 *)
(* - BEAL_PAIR_FIFTH_DESCENT_COPRIME: ring_coprime O (a,b) is the Bezout     *)
(*   form s a + t b = 1 with s, t in O (O is a principal ideal domain). The  *)
(*   laws of coprimality that the proofs use are _COPRIME_SYM,               *)
(*   _COPRIME_ADD_MUL (a + b c is prime to b if a is), _COPRIME_DVD_RIGHT    *)
(*   (a is prime to every divisor of b if it is prime to b), _COPRIME_RMUL,  *)
(*   _COPRIME_RPOW (products and powers on the right), _COPRIME_INTCAST      *)
(*   (coprime integers are coprime in O), _COPRIME_ZETA_MUL (the unit z5 as  *)
(*   a factor on the right).                                                 *)
(* - _LAMBDA: 5 = (z5 - 1) q and (z5 - 1)^4 = 5 e with explicit q, e in O;   *)
(*   _COPRIME_LAMBDA_5: prime to z5 - 1 implies prime to 5.                  *)
(* - _FACTOR (in O, for coprime x, y and x + y = b a with a prime to b and   *)
(*   to 5: x^5 + y^5 = a c with c prime to a), _RAMIFIED_LEMMA (the first    *)
(*   step of BEAL_PAIR_FIFTH_RAMIFIED: a is prime to z5 - 1), _INT_COP0,     *)
(*   _INT_COP1 (the coprimality steps of BEAL_PAIR_FIFTH_SUM_DESCENT).       *)
(* - _UNIT, _UNIT_MUL, _UNIT_POW, _UNIT_INV: units of O in complex notation; *)
(*   the inverse of a unit is the complex inverse and is a unit.             *)
(* - _HOM31: a ring homomorphism from O to integer_mod_ring 31 with          *)
(*   z5 |-> 2 (from BEAL_PAIR_FIFTH_UNIVERSAL of                             *)
(*   Beal/beal_pair_fifth_ring.ml). _MOD3: for m not divisible by 3 and      *)
(*   every n there are u < 3 and a, b with n + 3 a = m u + 3 b.              *)
(* - the tactic BEAL_PAIR_FIFTH_DESCENT_IN_TAC proves t IN ring_carrier O    *)
(*   for t built by + - * -- pow from integers, z5 and assumed members.      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_PAIR_FIFTH_RAMIFIED, _TWIST_ASSOC are stated for the ring O and    *)
(*   its root z5; coprimality is ring_coprime (the Bezout form, in the       *)
(*   principal ideal domain O).                                              *)
(* - _GENERATOR: the exponent m is a natural number (g^(-m) = g^(2m)         *)
(*   (g^(-m))^3, so nothing is lost); complex powers have natural            *)
(*   exponents.                                                              *)
(* - _USE_NONCUBE is stated for the units of O and 1 + z5; in its proof the  *)
(*   relation between the exponents is n + 3 a = m u + 3 b with natural      *)
(*   numbers a, b, and the cube root taken is (v0^u)^-1 g^b (g^a)^-1 w.      *)
(*                                                                           *)
(* Used in Beal/beal_pair_fifth.ml (BEAL_PAIR_FIFTH_LOWER).                  *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_fifth_base.ml";;
needs "Beal/beal_pair_fifth_ring.ml";;
needs "Beal/beal_pair_fifth_pid.ml";;
needs "Beal/beal_pair_fifth_units.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The sum: x + y = 25^d b^3. Integers only.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT_PRIME5 = prove
 (`int_prime(&5)`,
  REWRITE_TAC[INT_PRIME] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[]);;

(* The coprimality steps, with a variable f in place of the numeral 5.       *)

let BEAL_PAIR_FIFTH_DESCENT_INT_COP1 = prove
 (`!x y f k w:int.
      coprime(x,y) /\ x + y = f * k
      ==> coprime(f * (x + y),y pow 4 + (x + y) * w)`,
  REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; INT_POW_ADD; INT_POW_2] THEN
  INTEGER_TAC);;

let BEAL_PAIR_FIFTH_DESCENT_INT_COP0 = prove
 (`!x y f w:int.
      coprime(x,y) /\ coprime(x + y,f)
      ==> coprime(x + y,f * y pow 4 + (x + y) * w)`,
  REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; INT_POW_ADD; INT_POW_2] THEN
  INTEGER_TAC);;

let BEAL_PAIR_FIFTH_SUM_DESCENT = prove
 (`!(x:int) (y:int) (z:int).
        coprime(x,y) /\ x pow 5 + y pow 5 = z pow 3
        ==> ?d (b:int). (d = 0 /\ coprime(x + y,&5) \/ d = 1) /\
                        x + y = &25 pow d * b pow 3`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(&5:int) divides (x + y)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `k:int` o GEN_REWRITE_RULE I [int_divides]) THEN
    MP_TAC(SPECL
     [`3`; `&5 * (x + y):int`;
      `y pow 4 + (x + y) *
       (--(&2 * y pow 3) +
        &5 * k * (&2 * y pow 2 + &5 * k * (--y + k))):int`;
      `z:int`] INT_COPRIME_POW_ODD) THEN
    ANTS_TAC THENL
     [CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_PAIR_FIFTH_DESCENT_INT_COP1];
        UNDISCH_TAC `(x:int) pow 5 + y pow 5 = z pow 3` THEN
        UNDISCH_TAC `x + y:int = &5 * k` THEN CONV_TAC INT_RING];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
      (ASSUME_TAC o CONJUNCT1))) THEN
    SUBGOAL_THEN `(&5:int) divides r` MP_TAC THENL
     [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
      ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_PRIME5; INT_DIVIDES_RMUL;
        INT_DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`1`; `b:int`] THEN ASM_SMT_TAC[];
    SUBGOAL_THEN `coprime(x + y:int,&5)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; BEAL_PAIR_FIFTH_DESCENT_PRIME5];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`3`; `x + y:int`;
      `&5 * y pow 4 + (x + y) *
       (--(&10 * y pow 3) +
        (x + y) * (&10 * y pow 2 + (x + y) * (--(&5 * y) + (x + y)))):int`;
      `z:int`] INT_COPRIME_POW_ODD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_INT_COP0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
      (ASSUME_TAC o CONJUNCT1))) THEN
    MAP_EVERY EXISTS_TAC [`0`; `r:int`] THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Membership in O, and coprimality in O in the Bezout form, with the laws   *)
(* of coprimality that the proofs use.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT_IN_TAC =
  let cls = CONJUNCTS BEAL_PAIR_FIFTH_RING_CLOSED in
  let cint = el 0 cls and cnum = el 1 cls and czeta = el 2 cls
  and cadd = el 3 cls and csub = el 4 cls and cmul = el 5 cls
  and cneg = el 6 cls and cpow = el 7 cls in
  let rec tac g =
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    MATCH_ACCEPT_TAC cint ORELSE MATCH_ACCEPT_TAC cnum ORELSE
    ACCEPT_TAC czeta ORELSE
    (MATCH_MP_TAC cadd THEN CONJ_TAC THEN tac) ORELSE
    (MATCH_MP_TAC csub THEN CONJ_TAC THEN tac) ORELSE
    (MATCH_MP_TAC cmul THEN CONJ_TAC THEN tac) ORELSE
    (MATCH_MP_TAC cneg THEN tac) ORELSE
    (MATCH_MP_TAC cpow THEN tac)) g in
  tac;;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME = prove
 (`!a b. ring_coprime beal_pair_fifth_ring (a,b) <=>
         a IN ring_carrier beal_pair_fifth_ring /\
         b IN ring_carrier beal_pair_fifth_ring /\
         ?s t. s IN ring_carrier beal_pair_fifth_ring /\
               t IN ring_carrier beal_pair_fifth_ring /\
               s * a + t * b = Cx(&1)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING;
           BEAL_PAIR_FIFTH_RING_PID] THEN
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_RING_CLAUSES; COMPLEX_MUL_SYM]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM = prove
 (`!a b. ring_coprime beal_pair_fifth_ring (a,b)
         ==> ring_coprime beal_pair_fifth_ring (b,a)`,
  MESON_TAC[RING_COPRIME_SYM]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL = prove
 (`!a b c. ring_coprime beal_pair_fifth_ring (a,b) /\
           c IN ring_carrier beal_pair_fifth_ring
           ==> ring_coprime beal_pair_fifth_ring (a + b * c,b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PAIR_FIFTH_DESCENT_COPRIME] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [BEAL_PAIR_FIFTH_DESCENT_IN_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:complex`; `t - s * c:complex`] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
    BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
    UNDISCH_TAC `s * a + t * b = Cx(&1)` THEN CONV_TAC COMPLEX_RING]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_DVD_RIGHT = prove
 (`!a b c e. ring_coprime beal_pair_fifth_ring (a,b) /\
             c IN ring_carrier beal_pair_fifth_ring /\
             e IN ring_carrier beal_pair_fifth_ring /\
             b = c * e
             ==> ring_coprime beal_pair_fifth_ring (a,c)`,
  ASM_SMT_TAC[RING_COPRIME_RMUL; BEAL_PAIR_FIFTH_RING_CLAUSES; PID_IMP_UFD;
    BEAL_PAIR_FIFTH_RING_PID; RING_COPRIME_IN_CARRIER]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_RMUL = prove
 (`!a b c. ring_coprime beal_pair_fifth_ring (a,b) /\
           ring_coprime beal_pair_fifth_ring (a,c)
           ==> ring_coprime beal_pair_fifth_ring (a,b * c)`,
  ASM_SMT_TAC[RING_COPRIME_RMUL; BEAL_PAIR_FIFTH_RING_CLAUSES; PID_IMP_UFD;
    BEAL_PAIR_FIFTH_RING_PID; RING_COPRIME_IN_CARRIER]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_RPOW = prove
 (`!a b n. ring_coprime beal_pair_fifth_ring (a,b)
           ==> ring_coprime beal_pair_fifth_ring (a,b pow n)`,
  ASM_SMT_TAC[RING_COPRIME_RPOW; BEAL_PAIR_FIFTH_RING_CLAUSES; PID_IMP_UFD;
    BEAL_PAIR_FIFTH_RING_PID; RING_COPRIME_IN_CARRIER]);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_INTCAST = prove
 (`!x y:int.
        coprime(x,y)
        ==> ring_coprime beal_pair_fifth_ring
              (Cx(real_of_int x),Cx(real_of_int y))`,
  ASM_SMT_TAC[INT_COPRIME_BEZOUT; int_add_th; int_mul_th;
    BEAL_PAIR_FIFTH_DESCENT_COPRIME; BEAL_PAIR_FIFTH_RING_CLOSED; CX_MUL;
    CX_ADD]);;

(* The unit z5 as a factor on the right.                                     *)

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_ZETA_MUL = prove
 (`!a b. ring_coprime beal_pair_fifth_ring (a,b)
         ==> ring_coprime beal_pair_fifth_ring (a,beal_pair_fifth_zeta * b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PAIR_FIFTH_DESCENT_COPRIME] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [BEAL_PAIR_FIFTH_DESCENT_IN_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`s:complex`; `t * beal_pair_fifth_zeta pow 4`] THEN
  REPEAT CONJ_TAC THENL
   [BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
    BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
    UNDISCH_TAC `s * a + t * b = Cx(&1)` THEN
    MP_TAC BEAL_PAIR_FIFTH_ZETA_POW5 THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A factorization of x^5 + y^5 in the ring O.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT_FACTOR = prove
 (`!x y a b.
        ring_coprime beal_pair_fifth_ring (x,y) /\
        ring_coprime beal_pair_fifth_ring (a,b) /\
        ring_coprime beal_pair_fifth_ring (a,Cx(&5)) /\
        x + y = b * a
        ==> ?c. ring_coprime beal_pair_fifth_ring (a,c) /\
                a * c = x pow 5 + y pow 5`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun th -> STRIP_ASSUME_TAC(MATCH_MP RING_COPRIME_IN_CARRIER th))
   [ASSUME `ring_coprime beal_pair_fifth_ring (x,y)`;
    ASSUME `ring_coprime beal_pair_fifth_ring (a,b)`] THEN
  EXISTS_TAC
   `b * (Cx(&5) * y pow 4 +
         a * b * (--(Cx(&10) * y pow 3) +
                  (b * a) * (Cx(&10) * y pow 2 +
                             (b * a) * (--(Cx(&5) * y) + b * a))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_RMUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL THEN
    CONJ_TAC THENL [ALL_TAC; BEAL_PAIR_FIFTH_DESCENT_IN_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_RMUL THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_RPOW THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_DVD_RIGHT THEN
    MAP_EVERY EXISTS_TAC [`x + y * Cx(&1)`; `b:complex`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM THEN
      MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; BEAL_PAIR_FIFTH_DESCENT_IN_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x + y:complex = b * a` THEN CONV_TAC COMPLEX_RING];
    UNDISCH_TAC `x + y:complex = b * a` THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The power of z5 - 1 in x + z5 y.                                          *)
(* ------------------------------------------------------------------------- *)

(* 5 = (z5 - 1) q and (z5 - 1)^4 = 5 e.                                      *)

let BEAL_PAIR_FIFTH_DESCENT_LAMBDA = prove
 (`Cx(&5) =
   (beal_pair_fifth_zeta - Cx(&1)) *
   --((beal_pair_fifth_zeta - Cx(&1)) pow 3 +
      Cx(&5) * ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
                Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2))) /\
   (beal_pair_fifth_zeta - Cx(&1)) pow 4 =
   Cx(&5) *
   --((beal_pair_fifth_zeta - Cx(&1)) *
      ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
       Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)) + Cx(&1))`,
  MP_TAC BEAL_PAIR_FIFTH_ZETA_PHI THEN CONV_TAC COMPLEX_RING);;

let BEAL_PAIR_FIFTH_DESCENT_COPRIME_LAMBDA_5 = prove
 (`!a. ring_coprime beal_pair_fifth_ring (a,beal_pair_fifth_zeta - Cx(&1))
       ==> ring_coprime beal_pair_fifth_ring (a,Cx(&5))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `4` o MATCH_MP
    BEAL_PAIR_FIFTH_DESCENT_COPRIME_RPOW) THEN
  DISCH_TAC THEN MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_DVD_RIGHT THEN
  EXISTS_TAC `(beal_pair_fifth_zeta - Cx(&1)) pow 4` THEN
  EXISTS_TAC
   `--((beal_pair_fifth_zeta - Cx(&1)) *
       ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
        Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)) + Cx(&1))` THEN
  ASM_REWRITE_TAC[GSYM(CONJUNCT2 BEAL_PAIR_FIFTH_DESCENT_LAMBDA)] THEN
  CONJ_TAC THEN BEAL_PAIR_FIFTH_DESCENT_IN_TAC);;

let BEAL_PAIR_FIFTH_DESCENT_RAMIFIED_ALG = prove
 (`!x y b r q:complex.
        Cx(&5) = (r - Cx(&1)) * q /\ x + y = Cx(&25) pow 1 * b pow 3
        ==> x + y * Cx(&1) =
            (r - Cx(&1)) * ((r - Cx(&1)) * q pow 2 * b pow 3) /\
            x + r * y =
            (r - Cx(&1)) pow 1 * (y + (r - Cx(&1)) * q pow 2 * b pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* The first step: a is prime to z5 - 1.                                     *)

let BEAL_PAIR_FIFTH_DESCENT_RAMIFIED_LEMMA = prove
 (`!x y b d.
        b IN ring_carrier beal_pair_fifth_ring /\
        ring_coprime beal_pair_fifth_ring (x,y) /\
        (d = 0 /\ ring_coprime beal_pair_fifth_ring (x + y,Cx(&5)) \/
         d = 1) /\
        x + y = Cx(&25) pow d * b pow 3
        ==> ?a. x + beal_pair_fifth_zeta * y =
                (beal_pair_fifth_zeta - Cx(&1)) pow d * a /\
                ring_coprime beal_pair_fifth_ring
                  (a,beal_pair_fifth_zeta - Cx(&1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `x + beal_pair_fifth_zeta * y` THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `x + beal_pair_fifth_zeta * y =
      (x + y) + (beal_pair_fifth_zeta - Cx(&1)) * y`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_DVD_RIGHT THEN
    EXISTS_TAC `Cx(&5)` THEN
    EXISTS_TAC
     `--((beal_pair_fifth_zeta - Cx(&1)) pow 3 +
         Cx(&5) * ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
                   Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)))` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      ACCEPT_TAC(CONJUNCT1 BEAL_PAIR_FIFTH_DESCENT_LAMBDA)];
    MP_TAC(ISPECL
     [`x:complex`; `y:complex`; `b:complex`; `beal_pair_fifth_zeta`;
      `--((beal_pair_fifth_zeta - Cx(&1)) pow 3 +
          Cx(&5) * ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
                    Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)))`]
     BEAL_PAIR_FIFTH_DESCENT_RAMIFIED_ALG) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_LAMBDA];
      STRIP_TAC] THEN
    EXISTS_TAC
     `y + (beal_pair_fifth_zeta - Cx(&1)) *
          --((beal_pair_fifth_zeta - Cx(&1)) pow 3 +
             Cx(&5) * ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
                       Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)))
          pow 2 * b pow 3` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL THEN
    CONJ_TAC THENL [ALL_TAC; BEAL_PAIR_FIFTH_DESCENT_IN_TAC] THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_DVD_RIGHT THEN
    EXISTS_TAC `x + y * Cx(&1)` THEN
    EXISTS_TAC
     `(beal_pair_fifth_zeta - Cx(&1)) *
      --((beal_pair_fifth_zeta - Cx(&1)) pow 3 +
         Cx(&5) * ((beal_pair_fifth_zeta - Cx(&1)) pow 2 +
                   Cx(&2) * (beal_pair_fifth_zeta - Cx(&1)) + Cx(&2)))
      pow 2 * b pow 3` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_SYM THEN
      MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_COPRIME_ADD_MUL THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; BEAL_PAIR_FIFTH_DESCENT_IN_TAC];
      BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

let BEAL_PAIR_FIFTH_RAMIFIED = prove
 (`!x y b d.
        b IN ring_carrier beal_pair_fifth_ring /\
        ring_coprime beal_pair_fifth_ring (x,y) /\
        (d = 0 /\ ring_coprime beal_pair_fifth_ring (x + y,Cx(&5)) \/
         d = 1) /\
        x + y = Cx(&25) pow d * b pow 3
        ==> ?a. a IN ring_carrier beal_pair_fifth_ring /\
                x + beal_pair_fifth_zeta * y =
                (beal_pair_fifth_zeta - Cx(&1)) pow d * a /\
                ring_coprime beal_pair_fifth_ring
                  (a,(beal_pair_fifth_zeta - Cx(&1)) pow d) /\
                ring_coprime beal_pair_fifth_ring (a,Cx(&5))`,
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_RAMIFIED_LEMMA;
    BEAL_PAIR_FIFTH_DESCENT_COPRIME_RPOW;
    BEAL_PAIR_FIFTH_DESCENT_COPRIME_LAMBDA_5; RING_COPRIME_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The twist equation up to a unit.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_TWIST_ASSOC = prove
 (`!(x:int) (y:int) (z:int) (b:int) d.
        coprime(x,y) /\ x pow 5 + y pow 5 = z pow 3 /\
        (d = 0 /\ coprime(x + y,&5) \/ d = 1) /\
        x + y = &25 pow d * b pow 3
        ==> ?v a. ring_unit beal_pair_fifth_ring v /\
                  a IN ring_carrier beal_pair_fifth_ring /\
                  Cx(real_of_int x) + beal_pair_fifth_zeta * Cx(real_of_int y) =
                  (beal_pair_fifth_zeta - Cx(&1)) pow d * v * a pow 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(SPECL
   [`Cx(real_of_int x)`; `Cx(real_of_int y)`; `Cx(real_of_int b)`; `d:num`]
   BEAL_PAIR_FIFTH_RAMIFIED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      ASM_SIMP_TAC[BEAL_PAIR_FIFTH_DESCENT_COPRIME_INTCAST];
      ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_COPRIME_INTCAST; CX_ADD];
      ASM_SMT_TAC[CX_ADD;
        CX_MUL; CX_POW]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`Cx(real_of_int x)`; `beal_pair_fifth_zeta * Cx(real_of_int y)`;
    `a:complex`; `(beal_pair_fifth_zeta - Cx(&1)) pow d`]
   BEAL_PAIR_FIFTH_DESCENT_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_COPRIME_ZETA_MUL;
     BEAL_PAIR_FIFTH_DESCENT_COPRIME_INTCAST];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`beal_pair_fifth_ring`; `a:complex`; `c:complex`; `Cx(real_of_int z)`;
    `3`] UFD_COPRIME_MUL_POW) THEN
  REWRITE_TAC[BEAL_PAIR_FIFTH_RING_UFD; BEAL_PAIR_FIFTH_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_COPRIME_IN_CARRIER o
      check ((=) `c:complex` o rand o rand o concl)) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(x:int) pow 5 + y pow 5 = z pow 3` THEN
      DISCH_THEN(MP_TAC o AP_TERM `\i. Cx(real_of_int i)`) THEN
      REWRITE_TAC[int_add_th; int_pow_th; CX_ADD; CX_POW] THEN
      ASM_SMT_TAC[COMPLEX_POW_MUL; BEAL_PAIR_FIFTH_ZETA_POW5; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units of O in complex notation.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT_UNIT = prove
 (`!a. ring_unit beal_pair_fifth_ring a <=>
       a IN ring_carrier beal_pair_fifth_ring /\
       ?b. b IN ring_carrier beal_pair_fifth_ring /\ a * b = Cx(&1)`,
  REWRITE_TAC[ring_unit; BEAL_PAIR_FIFTH_RING_CLAUSES]);;

let BEAL_PAIR_FIFTH_DESCENT_UNIT_MUL = prove
 (`!a b. ring_unit beal_pair_fifth_ring a /\ ring_unit beal_pair_fifth_ring b
         ==> ring_unit beal_pair_fifth_ring (a * b)`,
  ASM_SMT_TAC[RING_UNIT_MUL; BEAL_PAIR_FIFTH_RING_CLAUSES]);;

let BEAL_PAIR_FIFTH_DESCENT_UNIT_POW = prove
 (`!a n. ring_unit beal_pair_fifth_ring a
         ==> ring_unit beal_pair_fifth_ring (a pow n)`,
  ASM_SMT_TAC[RING_UNIT_POW; BEAL_PAIR_FIFTH_RING_CLAUSES]);;

let BEAL_PAIR_FIFTH_DESCENT_UNIT_INV = prove
 (`!a. ring_unit beal_pair_fifth_ring a
       ==> ring_unit beal_pair_fifth_ring (inv a) /\ a * inv a = Cx(&1)`,
  GEN_TAC THEN REWRITE_TAC[BEAL_PAIR_FIFTH_DESCENT_UNIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `inv a:complex = b` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A generator of the units modulo cubes.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT_GENERATOR_ALG = prove
 (`!t g1 h1:complex.
        t pow 10 = Cx(&1) /\ g1 * h1 = Cx(&1)
        ==> t * t pow 9 = Cx(&1) /\
            t * g1 = g1 * (t pow 7) pow 3 /\
            t * h1 = g1 pow 2 * (t pow 7 * h1) pow 3`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let BEAL_PAIR_FIFTH_GENERATOR = prove
 (`?g. ring_unit beal_pair_fifth_ring g /\
       !x. ring_unit beal_pair_fifth_ring x
           ==> ?m w. ring_unit beal_pair_fifth_ring w /\
                     x = g pow m * w pow 3`,
  X_CHOOSE_THEN `g:complex` STRIP_ASSUME_TAC
    BEAL_PAIR_FIFTH_RING_UNIT_RANK THEN
  EXISTS_TAC `g:complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:complex` (X_CHOOSE_THEN `m:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(SPECL [`g:complex`; `m:num`] BEAL_PAIR_FIFTH_DESCENT_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP BEAL_PAIR_FIFTH_DESCENT_UNIT_INV) THEN
  MP_TAC(SPECL [`t:complex`; `(g:complex) pow m`; `inv((g:complex) pow m)`]
    BEAL_PAIR_FIFTH_DESCENT_GENERATOR_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit beal_pair_fifth_ring (t pow 7)` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_UNIT_POW THEN
    ASM_REWRITE_TAC[BEAL_PAIR_FIFTH_DESCENT_UNIT] THEN
    EXISTS_TAC `(t:complex) pow 9` THEN
    ASM_REWRITE_TAC[] THEN BEAL_PAIR_FIFTH_DESCENT_IN_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_UNIT_MUL; COMPLEX_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* The unit 1 + z5 is not a cube.                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_ONE_ADD_UNIT = prove
 (`ring_unit beal_pair_fifth_ring (Cx(&1) + beal_pair_fifth_zeta)`,
  SIMP_TAC[ring_unit; BEAL_PAIR_FIFTH_RING_CLAUSES;
    BEAL_PAIR_FIFTH_RING_CLOSED] THEN
  EXISTS_TAC `--(beal_pair_fifth_zeta + beal_pair_fifth_zeta pow 3)` THEN
  SIMP_TAC[BEAL_PAIR_FIFTH_RING_CLOSED] THEN
  MP_TAC BEAL_PAIR_FIFTH_ZETA_PHI THEN CONV_TAC COMPLEX_RING);;

(* The 31 residues: i is replaced by i rem 31, a natural number below 31.    *)

let BEAL_PAIR_FIFTH_NONCUBE_31 = prove
 (`!i:int. ~((i pow 3 == &3) (mod &31))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  MP_TAC(SPECL [`i:int`; `&31:int`] INT_DIVISION) THEN
  CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SPEC_TAC(`i rem &31`,`j:int`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC INT_REDUCE_CONV);;

(* The homomorphism to Z/31 with z5 |-> 2, from BEAL_PAIR_FIFTH_UNIVERSAL.   *)

let BEAL_PAIR_FIFTH_DESCENT_HOM31 = prove
 (`?f. ring_homomorphism (beal_pair_fifth_ring,integer_mod_ring 31) f /\
       f beal_pair_fifth_zeta = &2`,
  MATCH_MP_TAC BEAL_PAIR_FIFTH_UNIVERSAL THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 31`;
           IN_ELIM_THM] THEN
  CONV_TAC INT_REDUCE_CONV);;

let BEAL_PAIR_FIFTH_NONCUBE = prove
 (`!w. ring_unit beal_pair_fifth_ring w
       ==> ~(w pow 3 = Cx(&1) + beal_pair_fifth_zeta)`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  X_CHOOSE_THEN `f:complex->int` STRIP_ASSUME_TAC
    BEAL_PAIR_FIFTH_DESCENT_HOM31 THEN
  DISCH_THEN(MP_TAC o AP_TERM `f:complex->int`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`w:complex`; `3`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Cx(&1)`; `beal_pair_fifth_zeta`] o
    MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[BEAL_PAIR_FIFTH_RING_CLAUSES; INTEGER_MOD_RING_CLAUSES;
                  BEAL_PAIR_FIFTH_RING_CLOSED] THEN
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_NONCUBE_31; INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Every unit of O is a power of 1 + z5 times a cube.                        *)
(* ------------------------------------------------------------------------- *)

(* The choice of u.                                                          *)

let BEAL_PAIR_FIFTH_DESCENT_MOD3 = prove
 (`!m n. ~(3 divides m)
         ==> ?u a b. u < 3 /\ n + a * 3 = m * u + b * 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `3`] CONG_SOLVE_UNIQUE) THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_CONV `prime 3`; ARITH_EQ] THEN
  ASM_SMT_TAC[cong; nat_mod]);;

let BEAL_PAIR_FIFTH_DESCENT_POW_SWAP = prove
 (`!(x:complex) m n. (x pow m) pow n = (x pow n) pow m`,
  ASM_SMT_TAC[COMPLEX_POW_POW]);;

let BEAL_PAIR_FIFTH_DESCENT_USE_ALG = prove
 (`!p1 q1 a1 b1 v1 w e1 ia iv:complex.
        p1 * a1 pow 3 = q1 * b1 pow 3 /\ e1 = q1 * v1 pow 3 /\
        a1 * ia = Cx(&1) /\ v1 * iv = Cx(&1)
        ==> p1 * w pow 3 = e1 * (iv * b1 * ia * w) pow 3`,
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let BEAL_PAIR_FIFTH_USE_NONCUBE = prove
 (`!v. ring_unit beal_pair_fifth_ring v
       ==> ?u w. u < 3 /\ ring_unit beal_pair_fifth_ring w /\
                 v = (Cx(&1) + beal_pair_fifth_zeta) pow u * w pow 3`,
  X_CHOOSE_THEN `g:complex` STRIP_ASSUME_TAC BEAL_PAIR_FIFTH_GENERATOR THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cx(&1) + beal_pair_fifth_zeta`) THEN
  REWRITE_TAC[BEAL_PAIR_FIFTH_ONE_ADD_UNIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `v0:complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(3 divides m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[divides; BEAL_PAIR_FIFTH_NONCUBE;
     BEAL_PAIR_FIFTH_DESCENT_UNIT_MUL; BEAL_PAIR_FIFTH_DESCENT_UNIT_POW;
     COMPLEX_POW_MUL; COMPLEX_POW_POW];
    ALL_TAC] THEN
  X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:complex`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_DESCENT_MOD3) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `a:num`
    (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`g:complex`; `a:num`] BEAL_PAIR_FIFTH_DESCENT_UNIT_POW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP BEAL_PAIR_FIFTH_DESCENT_UNIT_INV) THEN
  MP_TAC(SPECL [`v0:complex`; `u:num`] BEAL_PAIR_FIFTH_DESCENT_UNIT_POW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP BEAL_PAIR_FIFTH_DESCENT_UNIT_INV) THEN
  MAP_EVERY EXISTS_TAC
   [`u:num`;
    `inv((v0:complex) pow u) * g pow b * inv((g:complex) pow a) * w`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_SMT_TAC[BEAL_PAIR_FIFTH_DESCENT_UNIT_MUL;
      BEAL_PAIR_FIFTH_DESCENT_UNIT_POW];
    UNDISCH_TAC `v:complex = g pow n * w pow 3` THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_DESCENT_USE_ALG THEN
    MAP_EVERY EXISTS_TAC
     [`((g:complex) pow m) pow u`; `(g:complex) pow a`;
      `(v0:complex) pow u`] THEN
    ASM_SMT_TAC[COMPLEX_POW_ADD; COMPLEX_POW_POW; COMPLEX_POW_MUL;
      BEAL_PAIR_FIFTH_DESCENT_POW_SWAP]]);;

(* ------------------------------------------------------------------------- *)
(* The descent.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_DESCENT = prove
 (`!(x:int) (y:int) (z:int).
        coprime(x,y) /\ x pow 5 + y pow 5 = z pow 3
        ==> ?b d u. d < 2 /\ u < 3 /\ beal_pair_fifth_conditions x y b d u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SUM_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `b:int`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_TWIST_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex` (X_CHOOSE_THEN `a:complex`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_USE_NONCUBE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `w:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`b:int`; `d:num`; `u:num`] THEN
  ASM_REWRITE_TAC[beal_pair_fifth_conditions] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w * a:complex` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`beal_pair_fifth_ring`; `w:complex`; `a:complex`]
      RING_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; BEAL_PAIR_FIFTH_RING_CLAUSES];
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_AC]]);;
