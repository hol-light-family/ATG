(* ========================================================================= *)
(* From the abc conjecture: a lower bound for the odd part of the radical    *)
(* of the values of a squarefree binary form.                                *)
(*                                                                           *)
(* odd_radical n is the product of the primes that occur in n to an odd      *)
(* power (odd_radical 0 = 1). It is squarefree and n = k^2 odd_radical n     *)
(* for some k: the squarefree part of n. It divides the radical of n; a      *)
(* prime p divides it iff index p n is odd (PRIME_DIVIDES_ODD_RADICAL); it   *)
(* divides every number divisible by these primes                            *)
(* (ODD_RADICAL_DIVIDES_DIVISOR); and for n nonzero the square of the        *)
(* radical divides n * odd_radical n (ABC_RADICAL_SQUARE_DIVIDES): a prime   *)
(* of index at least 2 occurs twice in n, a prime of index 1 once in n and   *)
(* once in odd_radical n.                                                    *)
(*                                                                           *)
(* - ABC_APP_ODD_RADICAL_FORM: let F(x,y) = sum(0..d) of                     *)
(*   a i x^i y^(d-i) be a binary form with integer coefficients and without  *)
(*   repeated factor (the hypotheses of ABC_APP_LANGEVIN_FORM). Then         *)
(*   for every e > 0 there is c > 0 with                                     *)
(*     c max(abs x, abs y)^(d - 4 - e) <= odd_radical(abs F(x,y))            *)
(*   for all coprime integers x, y with F(x,y) nonzero.                      *)
(* - ABC_ODD_CONTACT_SEXTIC: the case d = 6, e = 1 of the form               *)
(*   G(x,y) = (x^2 - y^2)(x^2 - 9 y^2)(x^2 - 25 y^2): there is C with        *)
(*     max(abs x, abs y) <= C odd_radical(abs G(x,y)).                       *)
(* - ABC_ODD_CONTACT_SEXTIC_DIVIDES: hence there is C with                   *)
(*     max(abs x, abs y) <= C abs D                                          *)
(*   for every nonzero integer D that is divisible by all the primes not     *)
(*   dividing 14 that occur in G(x,y) to an odd power. Here this takes the   *)
(*   place of the height estimate, Proposition 3.1, of M. Bhargava and       *)
(*   A. Burungale, A Diophantine definition of Z in Q (arXiv 2611.16130).    *)
(* M. Langevin, Liens entre le theoreme de Mason et la conjecture (abc),     *)
(* CRM Proc. Lecture Notes 19 (1999) 187-213; A. Granville, ABC allows us    *)
(* to count squarefrees, Internat. Math. Res. Notices 1998 no. 19 991-1009;  *)
(* A. Kozachinskiy, H. Pasten and X. Vidaux, Why should Z be Diophantine in  *)
(* Q?, arXiv 2611.17124 (section 5: the passage from the radical to the      *)
(* primes of odd index).                                                     *)
(*                                                                           *)
(* Proof. Put m = abs F(x,y) and H = max(abs x, abs y), so H >= 1. The       *)
(* bound of Langevin with e/2 gives c0 H^(d - 2 - e/2) <= rad m. Squaring,   *)
(*   c0^2 H^(2 d - 4 - e) <= (rad m)^2 <= m odd_radical(m)                   *)
(*                        <= K H^d odd_radical(m)                            *)
(* with K the sum of the abs(a i) (ABC_APP_LANGEVIN_FORM_UPPER); cancel H^d  *)
(* and take c = c0^2 / (K + 1). For the last theorem, odd_radical m is a     *)
(* product of distinct primes, each dividing 14 or D, so it divides          *)
(* 14 abs D.                                                                 *)
(* Internal lemmas (prefix ABC_APP_ODD_RADICAL_): _SUBSET, _FINITE (the      *)
(* primes of odd index are among the prime factors), _HEIGHT (H >= 1 for a   *)
(* coprime pair), _ALGEBRA (the real algebra above), _SEXTIC_SQUAREFREE (the *)
(* sextic has no multiple root), _INT_DIVISOR (odd_radical m <= N abs D when *)
(* every prime of odd index in m divides N or the nonzero integer D).        *)
(* Conventions: proved from ABC/abc_app_langevin.ml and stated without the   *)
(* antecedent abc_conjecture (it is the theorem ABC_RATIONAL_REDUCTION,      *)
(* cited in ABC/abc_app_lib.ml). As in ABC_APP_LANGEVIN_FORM, x and y        *)
(* are integers (int), the coefficients are real numbers with integer a i,   *)
(* and the value is the natural number m with real m = abs F(x,y). D is an   *)
(* integer (int), and a prime p divides it as the integer &p.                *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The product of the primes of odd index.                                   *)
(* ------------------------------------------------------------------------- *)

let odd_radical = new_definition
 `odd_radical (n:num) = nproduct {p | prime p /\ ODD(index p n)} (\p:num. p)`;;

let ABC_APP_ODD_RADICAL_SUBSET = prove
 (`!n. {p | prime p /\ ODD(index p n)} SUBSET abc_prime_factors n`,
  GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_ABC_PRIME_FACTORS] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `ODD(index p n)` THEN ASM_REWRITE_TAC[INDEX_0; ODD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[]);;

let ABC_APP_ODD_RADICAL_FINITE = prove
 (`!n. FINITE {p | prime p /\ ODD(index p n)}`,
  ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_PRIME_FACTORS;
    ABC_APP_ODD_RADICAL_SUBSET]);;

let ODD_RADICAL_NZ = prove
 (`!n. ~(odd_radical n = 0)`,
  ASM_SMT_TAC[odd_radical; NPRODUCT_EQ_0; ABC_APP_ODD_RADICAL_FINITE;
    PRIME_0]);;

let PRIME_DIVIDES_ODD_RADICAL = prove
 (`!n p. prime p ==> (p divides odd_radical n <=> ODD(index p n))`,
  ASM_SMT_TAC[odd_radical; ABC_APP_PRIMES_NPRODUCT_DIVIDES;
    ABC_APP_ODD_RADICAL_FINITE]);;

let ODD_RADICAL_DIVIDES_DIVISOR = prove
 (`!n d. (!p. prime p /\ ODD(index p n) ==> p divides d)
         ==> odd_radical n divides d`,
  ASM_SIMP_TAC[odd_radical; NPRODUCT_PRIMES_DIVIDES;
    ABC_APP_ODD_RADICAL_FINITE; IN_ELIM_THM]);;

let ODD_RADICAL_LE_DIVISOR = prove
 (`!n d. ~(d = 0) /\ (!p. prime p /\ ODD(index p n) ==> p divides d)
         ==> odd_radical n <= d`,
  MESON_TAC[ODD_RADICAL_DIVIDES_DIVISOR; DIVIDES_LE]);;

(* ------------------------------------------------------------------------- *)
(* The square of the radical divides n times the odd radical.                *)
(* ------------------------------------------------------------------------- *)

let ABC_RADICAL_SQUARE_DIVIDES = prove
 (`!n. ~(n = 0) ==> abc_radical n EXP 2 divides n * odd_radical n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_radical] THEN
  MATCH_MP_TAC ABC_APP_NPRODUCT_PRIMES_EXP_DIVIDES THEN
  REWRITE_TAC[FINITE_ABC_PRIME_FACTORS; IN_ABC_PRIME_FACTORS] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `2 <= index p n` THENL
   [ASM_SMT_TAC[DIVIDES_RMUL; PRIMEPOW_DIVIDES_INDEX];
    ALL_TAC] THEN
  SUBGOAL_THEN `index p n = 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
    ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP_2; DIVIDES_MUL2; PRIME_DIVIDES_ODD_RADICAL]);;

let ABC_RADICAL_SQUARE_LE = prove
 (`!n. ~(n = 0) ==> abc_radical n EXP 2 <= n * odd_radical n`,
  ASM_SMT_TAC[ABC_RADICAL_SQUARE_DIVIDES; DIVIDES_LE; MULT_EQ_0;
    ODD_RADICAL_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The height of a coprime pair, and the real algebra of the main step.      *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ODD_RADICAL_HEIGHT = prove
 (`!x y:int. coprime(x,y)
             ==> &1 <= max (real_of_int(abs x)) (real_of_int(abs y))`,
  ASM_SMT_TAC[int_coprime; INT_ADD_LID]);;

let ABC_APP_ODD_RADICAL_ALGEBRA = prove
 (`!(c:real) K H r m q d e.
        &0 < c /\ &0 <= K /\ &1 <= H /\ &0 <= q /\
        c * H rpow (&d - &2 - e / &2) <= r /\
        r pow 2 <= m * q /\ m <= K * H pow d
        ==> c pow 2 / (K + &1) * H rpow (&d - &4 - e) <= q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < H` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `a / b * c = (a * c) / b`; REAL_LE_LDIV_EQ;
    REAL_ARITH `&0 <= K ==> &0 < K + &1`] THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `H pow d` THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN
  TRANS_TAC REAL_LE_TRANS `(c * H rpow (&d - &2 - e / &2)) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[REAL_POW_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `h * c * k = c * h * k`] THEN
    ASM_SMT_TAC[RPOW_POW; RPOW_RPOW; RPOW_ADD];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(r:real) pow 2` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2; REAL_LE_MUL; RPOW_POS_LE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `m * q:real` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `(K * H pow d) * q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `H * q * (K + &1) = (K * H) * q + H * q`;
    REAL_LE_ADDR; REAL_LE_MUL; REAL_POW_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The odd radical bound for squarefree binary forms.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ODD_RADICAL_FORM = prove
 (`!(a:num->real) d e.
     (!i. integer(a i)) /\ ~(a d = &0 /\ a(d - 1) = &0) /\
     ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
           vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
     &0 < e
     ==> ?c. &0 < c /\
             !(x:int) (y:int) (m:num).
                coprime(x,y) /\
                &m = abs(sum(0..d) (\i. a i * real_of_int x pow i *
                                        real_of_int y pow (d - i))) /\
                ~(m = 0)
                ==> c * max (real_of_int(abs x)) (real_of_int(abs y)) rpow
                        (&d - &4 - e) <= &(odd_radical m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `e / &2`]
    ABC_APP_LANGEVIN_FORM) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c pow 2 / (sum(0..d) (\i. abs((a:num->real) i)) + &1)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_POW_LT; SUM_POS_LE_NUMSEG];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_APP_ODD_RADICAL_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC [`&(abc_radical m):real`; `&m:real`] THEN
  ASM_SIMP_TAC[ABC_APP_ODD_RADICAL_HEIGHT; REAL_POS; REAL_OF_NUM_POW;
               REAL_OF_NUM_MUL; REAL_OF_NUM_LE; ABC_RADICAL_SQUARE_LE;
               int_abs_th; ABC_APP_LANGEVIN_FORM_UPPER; SUM_POS_LE_NUMSEG;
                 REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* The split sextic (x^2 - y^2) (x^2 - 9 y^2) (x^2 - 25 y^2): the form with  *)
(* the coefficients -225, 259, -35, 1 at y^6, x^2 y^4, x^4 y^2, x^6.         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ODD_RADICAL_SEXTIC_SQUAREFREE = prove
 (`!z. ~(z pow 6 - Cx(&35) * z pow 4 + Cx(&259) * z pow 2 - Cx(&225) =
         Cx(&0) /\
         Cx(&6) * z pow 5 - Cx(&140) * z pow 3 + Cx(&518) * z = Cx(&0))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `z pow 6 - Cx(&35) * z pow 4 + Cx(&259) * z pow 2 - Cx(&225) =
    (z pow 2 - Cx(&1)) * (z pow 2 - Cx(&9)) * (z pow 2 - Cx(&25))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN CONV_TAC COMPLEX_RING);;

let ABC_ODD_CONTACT_SEXTIC = prove
 (`?C. &0 < C /\
       !(x:int) (y:int) (m:num).
          coprime(x,y) /\
          &m = abs((real_of_int x pow 2 - real_of_int y pow 2) *
                   (real_of_int x pow 2 - &9 * real_of_int y pow 2) *
                   (real_of_int x pow 2 - &25 * real_of_int y pow 2)) /\
          ~(m = 0)
          ==> max (real_of_int(abs x)) (real_of_int(abs y))
              <= C * &(odd_radical m)`,
  MP_TAC(SPECL
   [`\i:num. if i = 0 then -- &225 else if i = 2 then &259
             else if i = 4 then -- &35 else if i = 6 then &1 else &0`;
    `6`; `&1`] ABC_APP_ODD_RADICAL_FORM) THEN
  REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COMPLEX_MUL_LZERO;
              REAL_ADD_LID; COMPLEX_ADD_LID;
              real_pow; complex_pow; REAL_MUL_RID;
              COMPLEX_MUL_RID; REAL_MUL_LID; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REPEAT(COND_CASES_TAC THEN SIMP_TAC[INTEGER_CLOSED]);
      REAL_ARITH_TAC;
      REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `z:complex` THEN
      MP_TAC(SPEC_ALL ABC_APP_ODD_RADICAL_SEXTIC_SQUAREFREE) THEN
      REWRITE_TAC[COMPLEX_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `inv c:real` THEN ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_MUL_SYM;
    real_div; REAL_LE_RDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The bound by an integer divisible by the primes of odd index.             *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_ODD_RADICAL_INT_DIVISOR = prove
 (`!m N (D:int).
        ~(N = 0) /\ ~(D = &0) /\
        (!p. prime p /\ ~(p divides N) /\ ODD(index p m)
             ==> (&p:int) divides D)
        ==> &(odd_radical m) <= &N * real_of_int(abs D)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `N * num_of_int(abs(D:int))`]
    ODD_RADICAL_LE_DIVISOR) THEN
  ASM_SMT_TAC[MULT_EQ_0; DIVIDES_LMUL; num_divides; INT_DIVIDES_RABS;
    REAL_OF_NUM_MUL; int_of_num_th]);;

let ABC_ODD_CONTACT_SEXTIC_DIVIDES = prove
 (`?C. &0 < C /\
       !(x:int) (y:int) (m:num) (D:int).
          coprime(x,y) /\
          &m = abs((real_of_int x pow 2 - real_of_int y pow 2) *
                   (real_of_int x pow 2 - &9 * real_of_int y pow 2) *
                   (real_of_int x pow 2 - &25 * real_of_int y pow 2)) /\
          ~(m = 0) /\ ~(D = &0) /\
          (!p. prime p /\ ~(p divides 14) /\ ODD(index p m)
               ==> (&p:int) divides D)
          ==> max (real_of_int(abs x)) (real_of_int(abs y))
              <= C * real_of_int(abs D)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC
    ABC_ODD_CONTACT_SEXTIC THEN
  EXISTS_TAC `C * &14` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `C * &(odd_radical m)` THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL_EQ;
    ABC_APP_ODD_RADICAL_INT_DIVISOR]);;
