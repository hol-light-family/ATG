(* ========================================================================= *)
(* The Farey fractions and the Mertens function: the sum of cos(2 pi x) over *)
(* the Farey fractions x of order n is M(n), and so, by the Riemann          *)
(* hypothesis, O(n^(1/2 + e)) for every e > 0; the identity behind it; the   *)
(* number of the Farey fractions and the number of those up to a point.      *)
(*                                                                           *)
(*   FAREY_COS_SUM                                                           *)
(*     |- !n. sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}                     *)
(*                (\x. cos(&2 * pi * x)) =                                   *)
(*            sum (1..n) mobius                                              *)
(*                                                                           *)
(*   FAREY_COS_BOUND                                                         *)
(*     |- !e. &0 < e                                                         *)
(*            ==> ?C. !n. abs(sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}     *)
(*                                (\x. cos(&2 * pi * x)))                    *)
(*                        <= C * &n rpow (&1 / &2 + e)                       *)
(*                                                                           *)
(*   FAREY_SUM                                                               *)
(*     |- !n h. sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} h =               *)
(*              sum (1..n) (\k. sum (1..n DIV k) mobius *                    *)
(*                              sum (1..k) (\j. h(&j / &k)))                 *)
(*                                                                           *)
(* In the usual notation: the Farey fractions of order n are the rational    *)
(* numbers x with 0 < x <= 1 whose denominator is at most n (the Farey       *)
(* sequence of order n without its first term 0); those of order 5 are       *)
(*                                                                           *)
(*   1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 1.                         *)
(*                                                                           *)
(* M(y) = mu(1) + ... + mu(y) is the Mertens function, the sum of the        *)
(* Moebius function mu. The first statement says that the sum of             *)
(* cos(2 pi x) over the Farey fractions x of order n is M(n); for n = 5 the  *)
(* ten values add up to -2, and M(5) = 1 - 1 - 1 + 0 - 1. It is the real     *)
(* part of the classical identity that the sum of exp(2 pi i x) over the     *)
(* Farey fractions of order n is M(n): the fractions with the denominator q  *)
(* in lowest terms give Ramanujan's sum c_q(1) = mu(q). The second           *)
(* statement: for every e > 0 there is a constant C such that the sum is at  *)
(* most C n^(1/2 + e) in absolute value, for every n. This is the bound      *)
(* M(n) = O(n^(1/2 + e)) (MERTENS_FUNCTION_BOUND_NUM of                      *)
(* Extras/mertens_function.ml, with the sources there), a consequence of     *)
(* the Riemann hypothesis, which is the theorem RH_MAIN_RIEMANN_HYPOTHESIS   *)
(* of RH/riemann_hypothesis.ml: the statement has no hypothesis. The bound   *)
(* is in fact equivalent to the Riemann hypothesis, as the bound for M is;   *)
(* that direction is not proved here. FAREY_COS_SUM and the other            *)
(* identities of this file use no hypothesis at all.                         *)
(*                                                                           *)
(* The third statement is the identity behind the first: for every real      *)
(* function h the sum of h over the Farey fractions of order n is            *)
(*                                                                           *)
(*   the sum over k <= n of M([n/k]) (h(1/k) + h(2/k) + ... + h(k/k)),       *)
(*                                                                           *)
(* where [n/k] is the integer part of n/k. It carries the Mertens function   *)
(* to every sum over the Farey fractions, and it is the first step of the    *)
(* theorem of Franel and Landau, by which the Riemann hypothesis is          *)
(* equivalent to a statement on the distribution of the Farey fractions      *)
(* (J. Franel, "Les suites de Farey et le probleme des nombres premiers",    *)
(* and E. Landau, "Bemerkungen zu der vorstehenden Abhandlung von Herrn      *)
(* Franel", Nachrichten von der Gesellschaft der Wissenschaften zu           *)
(* Goettingen, Mathematisch-Physikalische Klasse, 1924, 198-201 and          *)
(* 202-206; H. M. Edwards, Riemann's zeta function, Academic Press, 1974,    *)
(* section 12.2). Extras/franel_landau.ml proves that statement from the     *)
(* hypothesis. For it this file draws four consequences from the identity:   *)
(*                                                                           *)
(*   FAREY_COUNT                                                             *)
(*     |- !n t. &0 <= t /\ t <= &1                                           *)
(*              ==> &(CARD {x | x IN {&a / &q | 1 <= a /\ a <= q /\          *)
(*                                              q <= n} /\                   *)
(*                              x <= t}) -                                   *)
(*                  &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) * t =     *)
(*                  --sum (1..n)                                             *)
(*                        (\k. sum (1..n DIV k) mobius * frac(&k * t))       *)
(*                                                                           *)
(*   FAREY_CARD                                                              *)
(*     |- !n. &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) =               *)
(*            sum (1..n) (\k. sum (1..n DIV k) mobius * &k)                  *)
(*                                                                           *)
(*   FAREY_SUM_FRACTIONS                                                     *)
(*     |- !n. 1 <= n                                                         *)
(*            ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} (\x. x) =       *)
(*                (&(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) + &1) /    *)
(*                &2                                                         *)
(*                                                                           *)
(*   FAREY_CARD_LOWER                                                        *)
(*     |- !n. &n pow 2                                                       *)
(*            <= &8 * &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n})         *)
(*                                                                           *)
(* In words, with m the number of the Farey fractions of order n and {y}     *)
(* the fractional part of y: for 0 <= t <= 1 the number of the Farey         *)
(* fractions x <= t is m t minus the sum over k <= n of M([n/k]) {k t}; m is *)
(* the sum over k <= n of M([n/k]) k (classically phi(1) + ... + phi(n) with *)
(* Euler's function phi, which is not used here); for n >= 1 the sum of the  *)
(* fractions is (m + 1) / 2; and m >= n^2 / 8 (the true size is              *)
(* 3 n^2 / pi^2). In the statements:                                         *)
(*                                                                           *)
(* - {&a / &q | 1 <= a /\ a <= q /\ q <= n} is the set of the real numbers   *)
(*   a/q with natural numbers 1 <= a <= q <= n; & embeds the natural numbers *)
(*   in the real numbers. Nothing is said of lowest terms: a set has each of *)
(*   its numbers once. The set is finite (FAREY_FINITE), it lies in the      *)
(*   interval 0 < x <= 1 (FAREY_RANGE), and it has an element if n >= 1      *)
(*   (FAREY_NONEMPTY).                                                       *)
(* - sum s h is the sum of h over the finite set s, CARD s is the number of  *)
(*   the elements of s, and 1..n is the set of the natural numbers from 1 to *)
(*   n. mobius (Library/multiplicative.ml of HOL Light) is the Moebius       *)
(*   function with real values, so that sum (1..y) mobius is M(y), and       *)
(*   n DIV k is the integer part of n/k.                                     *)
(* - frac y = y - floor y is the fractional part of the real number y        *)
(*   (Library/floor.ml), and x rpow y is x^y for real x > 0 and y            *)
(*   (Multivariate/transcendentals.ml); 0 rpow y is 0 for y > 0, so that     *)
(*   FAREY_COS_BOUND holds at n = 0, where the sum is empty.                 *)
(* - The constant C depends on e only.                                       *)
(*                                                                           *)
(* The route. No coprime pairs, no lowest terms and no enumeration of the    *)
(* fractions are used: "k x is an integer" (integer(&k * x),                 *)
(* Library/floor.ml) stands where the books have "the denominator of x       *)
(* divides k".                                                               *)
(* - Sums over the pairs k, l >= 1 with k l <= n. The sum of f(k) g(l) over  *)
(*   these pairs is the sum over m <= n of the Dirichlet convolution of f    *)
(*   and g at m, the sum of f(d) g(m/d) over the divisors d of m             *)
(*   (FAREY_CONVOLUTION_SUM; dirichlet_conv and DIRICHLET_CONV_VSUM of       *)
(*   Sieve/vaughan.ml). The convolution is commutative                       *)
(*   (DIRICHLET_CONV_SYM), so the sum can be taken over l first or over k    *)
(*   first (FAREY_HYPERBOLA).                                                *)
(* - The sum of M([y/k]) over k <= y is 1, for y >= 1                        *)
(*   (FAREY_MERTENS_DIV_SUM): it is the sum of mu(l) over the pairs with     *)
(*   k l <= y, that is, the sum over m <= y of the sum of mu over the        *)
(*   divisors of m, which is 1 for m = 1 and 0 otherwise                     *)
(*   (DIVISORSUM_MOBIUS of Library/multiplicative.ml).                       *)
(* - The denominator. For a Farey fraction x of order n let d be the least   *)
(*   k >= 1 such that k x is an integer. Then d <= n, and k x is an integer  *)
(*   exactly if d divides k (FAREY_DENOMINATOR): if k x is an integer, so    *)
(*   is (k mod d) x = k x - [k/d] (d x), and k mod d < d.                    *)
(* - For 1 <= k <= n the points j/k with 1 <= j <= k are the Farey           *)
(*   fractions x of order n such that k x is an integer, each once           *)
(*   (FAREY_MULTIPLES).                                                      *)
(* - For a Farey fraction x of order n the sum of M([n/k]) over the k <= n   *)
(*   such that k x is an integer is 1 (FAREY_UNIT): these k are the d l      *)
(*   with l <= [n/d] (SUM_MULTIPLES of Sieve/vaughan.ml), and                *)
(*   [n/(d l)] = [[n/d]/l], so that this is the sum of                       *)
(*   FAREY_MERTENS_DIV_SUM at y = [n/d].                                     *)
(* - FAREY_SUM: take the sum of M([n/k]) h(x) over the pairs of a k <= n     *)
(*   and a Farey fraction x of order n such that k x is an integer. Summed   *)
(*   over k first it is the sum of h over the Farey fractions (FAREY_UNIT);  *)
(*   summed over x first it is the right side (FAREY_MULTIPLES).             *)
(* - The sum of cos(2 pi j/k) over j <= k is the real part of the sum of     *)
(*   the k-th roots of unity, 1 for k = 1 and 0 otherwise                    *)
(*   (FAREY_COS_ROOT_SUM, from VSUM_COMPLEX_ROOT_UNITY of                    *)
(*   Multivariate/transcendentals.ml). So of FAREY_SUM for                   *)
(*   h(x) = cos(2 pi x) the term k = 1 alone is left, and it is M(n).        *)
(* - The count. For 0 <= t <= 1 the number of the j <= k with j/k <= t is    *)
(*   the integer part [k t] (FAREY_FLOOR_COUNT). So FAREY_SUM for the        *)
(*   function that is 1 at the x <= t and 0 elsewhere gives the number of    *)
(*   the Farey fractions x <= t as the sum of M([n/k]) [k t], and for the    *)
(*   function 1 it gives m as the sum of M([n/k]) k (FAREY_CARD). The first  *)
(*   minus t times the second is FAREY_COUNT, as [k t] - k t = -{k t}.       *)
(* - The sum of the fractions is FAREY_SUM for h(x) = x: the sum of the j/k  *)
(*   over j <= k is (k + 1) / 2 (SUM_NUMBERS of 100/fourier.ml), and the sum *)
(*   of the M([n/k]) over k <= n is 1.                                       *)
(* - The lower bound. By FAREY_CARD and FAREY_MERTENS_DIV_SUM, 2 m - 1 is    *)
(*   the sum over k <= n of M([n/k]) (2 k - 1), that is, of mu(l) (2 k - 1)  *)
(*   over the pairs with k l <= n. Taken over k first (FAREY_HYPERBOLA),     *)
(*   with 1 + 3 + ... + (2 j - 1) = j^2 (FAREY_ODD_SUM), it is               *)
(*       2 m - 1 = the sum over l <= n of mu(l) [n/l]^2                      *)
(*   (FAREY_CARD_SQUARES; classically this counts the pairs of coprime       *)
(*   numbers up to n). The term l = 1 is n^2. The others are at most         *)
(*   n^2 / l^2 in absolute value, and the sum of the 1 / l^2 over l >= 2 is  *)
(*   at most 1/4 + 1/2 (FAREY_INV_SQUARES, from SUM_INV_SQUARE_TAIL of       *)
(*   Sieve/nt.ml). So 2 m - 1 >= n^2 / 4.                                    *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   FAREY_CONVOLUTION_SUM  the sum of f(k) g(l) over the pairs with         *)
(*                          k l <= n is the sum over m <= n of the           *)
(*                          Dirichlet convolution of f and g at m            *)
(*   FAREY_HYPERBOLA        that sum, over l first or over k first           *)
(*   FAREY_MERTENS_DIV_SUM  the sum of M([y/k]) over k <= y is 1, for y >= 1 *)
(*   FAREY_FINITE           the Farey fractions of order n are finitely many *)
(*   FAREY_RANGE            they lie in the interval 0 < x <= 1              *)
(*   FAREY_NONEMPTY         there is one if n >= 1                           *)
(*   FAREY_MULTIPLES        the j/k, j <= k, are the Farey fractions x of    *)
(*                          order n with k x an integer, for 1 <= k <= n     *)
(*   FAREY_DENOMINATOR      a Farey fraction x of order n has a d <= n such  *)
(*                          that k x is an integer exactly if d divides k    *)
(*   FAREY_UNIT             the sum of M([n/k]) over the k <= n with k x an  *)
(*                          integer is 1, for a Farey fraction x of order n  *)
(*   FAREY_COS_ROOT_SUM     the sum of cos(2 pi j/k) over j <= k is 1 for    *)
(*                          k = 1 and 0 otherwise                            *)
(*   FAREY_FLOOR_COUNT      the number of the j <= k with j/k <= t is        *)
(*                          [k t], for 0 <= t <= 1                           *)
(*   FAREY_ODD_SUM          1 + 3 + ... + (2 j - 1) = j^2                    *)
(*   FAREY_CARD_SQUARES     2 m - 1 is the sum of mu(l) [n/l]^2 over l <= n  *)
(*   FAREY_INV_SQUARES      1/2^2 + 1/3^2 + ... + 1/n^2 <= 3/4               *)
(*                                                                           *)
(* Needs: Extras/mertens_function.ml (MERTENS_FUNCTION_BOUND_NUM, for        *)
(* FAREY_COS_BOUND only). Of HOL Light: Library/floor.ml (integer, floor,    *)
(* frac, INTEGER_CLOSED, INTEGER_POS, FLOOR, FLOOR_POS, FLOOR_NUM,           *)
(* FLOOR_DIV_DIV, REAL_LE_FLOOR, FRAC_FLOOR), Library/multiplicative.ml      *)
(* (mobius, MOBIUS_1, REAL_ABS_MOBIUS, DIVISORSUM_MOBIUS),                   *)
(* Multivariate/transcendentals.ml (cos, pi, rpow, VSUM_COMPLEX_ROOT_UNITY,  *)
(* CEXP_N, RE_CEXP, COS_NPI, COS_0), 100/fourier.ml (SUM_NUMBERS),           *)
(* Sieve/nt.ml (SUM_INV_SQUARE_TAIL) and Sieve/vaughan.ml (dirichlet_conv,   *)
(* DIRICHLET_CONV_VSUM, DIRICHLET_CONV_SYM, SUM_MULTIPLES), with the sums    *)
(* over finite sets of the core (SUM_SUM_RESTRICT, SUM_IMAGE,                *)
(* SUM_RESTRICT_SET, SUM_DELTA, SUM_EQ_NUMSEG, SUM_CLAUSES_LEFT,             *)
(* SUM_CLAUSES_RIGHT, SUM_ABS_LE, CARD_EQ_SUM) and num_WOP,                  *)
(* REAL_OF_NUM_MOD, DIVIDES_MOD, LE_RDIV_EQ, DIV_DIV. The load of            *)
(* Extras/mertens_function.ml reads all of these files but                   *)
(* Sieve/vaughan.ml, which needs Sieve/nt.ml and 100/dirichlet.ml only.      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_function.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/multiplicative.ml";;
needs "Multivariate/transcendentals.ml";;
needs "100/fourier.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/vaughan.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sums over the pairs k, l >= 1 with k l <= n. FAREY_CONVOLUTION_SUM: the   *)
(* sum of f(k) g(l) over these pairs is the sum over m <= n of the           *)
(* Dirichlet convolution of f and g at m, the sum of f(d) g(m div d) over    *)
(* the divisors d of m: DIRICHLET_CONV_VSUM for the twist 1, read in the     *)
(* real numbers. FAREY_HYPERBOLA: so it can be taken over l first or over    *)
(* k first, as the convolution is commutative (DIRICHLET_CONV_SYM).          *)
(* ------------------------------------------------------------------------- *)

let FAREY_CONVOLUTION_SUM = prove
 (`!n f g. sum (1..n) (\k. f k * sum (1..n DIV k) g) =
           sum (1..n) (dirichlet_conv f g)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:num->real`; `g:num->real`; `\n:num. Cx(&1)`; `n:num`]
    DIRICHLET_CONV_VSUM) THEN
  REWRITE_TAC[VSUM_CX_NUMSEG; GSYM CX_MUL; CX_INJ; REAL_MUL_LID;
              REAL_MUL_RID; ETA_AX] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let FAREY_HYPERBOLA = prove
 (`!n f g. sum (1..n) (\k. f k * sum (1..n DIV k) g) =
           sum (1..n) (\l. g l * sum (1..n DIV l) f)`,
  REWRITE_TAC[FAREY_CONVOLUTION_SUM] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC DIRICHLET_CONV_SYM);;

(* ------------------------------------------------------------------------- *)
(* FAREY_MERTENS_DIV_SUM: the sum of M(y div l) over l <= y is 1, for        *)
(* y >= 1. By FAREY_CONVOLUTION_SUM it is the sum over m <= y of the         *)
(* convolution of mu and 1 at m, the sum of mu over the divisors of m,       *)
(* which is 1 for m = 1 and 0 otherwise (DIVISORSUM_MOBIUS).                 *)
(* ------------------------------------------------------------------------- *)

let FAREY_MERTENS_DIV_SUM = prove
 (`!y. 1 <= y ==> sum (1..y) (\l. sum (1..y DIV l) mobius) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`y:num`; `\k:num. &1`; `mobius`] FAREY_CONVOLUTION_SUM) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[DIRICHLET_CONV_SYM] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum (1..y) (\n. if n = 1 then &1 else &0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    SIMP_TAC[dirichlet_conv; LE_1; REAL_MUL_RID;
             REWRITE_RULE[ETA_AX] DIVISORSUM_MOBIUS];
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN ASM_REWRITE_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The Farey fractions of order n: finitely many real numbers x with         *)
(* 0 < x <= 1, and at least one of them for n >= 1.                          *)
(* ------------------------------------------------------------------------- *)

let FAREY_FINITE = prove
 (`!n. FINITE {&a / &q | 1 <= a /\ a <= q /\ q <= n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\(a,q). &a / &q) ((1..n) CROSS (1..n))` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
              IN_NUMSEG] THEN
  MESON_TAC[LE_TRANS]);;

let FAREY_RANGE = prove
 (`!n x. x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n} ==> &0 < x /\ x <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT;
              REAL_OF_NUM_LE]);;

let FAREY_NONEMPTY = prove
 (`!n. 1 <= n ==> ~({&a / &q | 1 <= a /\ a <= q /\ q <= n} = {})`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`&1 / &1`; `1`; `1`] THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_MULTIPLES: for 1 <= k <= n the points j/k, 1 <= j <= k, are the     *)
(* Farey fractions x of order n such that k x is an integer, each once.      *)
(* For such an x the integer k x is positive and at most k, as 0 < x <= 1.   *)
(* ------------------------------------------------------------------------- *)

let FAREY_MULTIPLES = prove
 (`!n k h. 1 <= k /\ k <= n
           ==> sum (1..k) (\j. h(&j / &k)) =
               sum {x | x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\
                        integer(&k * x)} h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\ integer(&k * x)} =
    IMAGE (\j. &j / &k) (1..k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG] THEN X_GEN_TAC `x:real` THEN
    GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FAREY_RANGE) THEN
      SUBGOAL_THEN `&0 < &k * x /\ &k * x <= &k * &1` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LE_LMUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
      ASM_SMT_TAC[INTEGER_POS; REAL_EQ_RDIV_EQ; REAL_MUL_SYM; REAL_MUL_RID;
                  REAL_OF_NUM_LT; REAL_OF_NUM_LE];
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; REAL_DIV_LMUL; REAL_LT_IMP_NZ;
                   INTEGER_CLOSED] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[REAL_OF_NUM_EQ; real_div; REAL_EQ_MUL_RCANCEL;
              REAL_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_DENOMINATOR: a Farey fraction x of order n has a denominator        *)
(* d <= n: k x is an integer exactly for the multiples k of d. It is the     *)
(* least k >= 1 such that k x is an integer; if k x is an integer, so is     *)
(* (k mod d) x = k x - (k div d) (d x), and k mod d < d, so k mod d = 0.     *)
(* ------------------------------------------------------------------------- *)

let FAREY_DENOMINATOR = prove
 (`!n x. x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n}
         ==> ?d. 1 <= d /\ d <= n /\ !k. integer(&k * x) <=> d divides k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= q /\ integer(&q * x)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ; CONJUNCT1 INTEGER_CLOSED];
    UNDISCH_THEN `x = &a / &q` (K ALL_TAC)] THEN
  MP_TAC(SPEC `\k. 1 <= k /\ integer(&k * x)` num_WOP) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NOT_LT; LE_TRANS]; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `integer(&(k MOD d) * x)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_MOD; REAL_ARITH
       `(k - q * d) * x:real = k * x - q * (d * x)`] THEN
      ASM_SIMP_TAC[INTEGER_CLOSED];
      ASM_SMT_TAC[DIVIDES_MOD; MOD_LT_EQ]];
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(d * t) * x:real = t * (d * x)`] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_UNIT: for a Farey fraction x of order n the sum of M(n div k) over  *)
(* the k <= n such that k x is an integer is 1. With d the denominator of x  *)
(* these k are the d l with l <= n div d (SUM_MULTIPLES), and                *)
(* n div (d l) = (n div d) div l, so that the sum is that of                 *)
(* FAREY_MERTENS_DIV_SUM at y = n div d.                                     *)
(* ------------------------------------------------------------------------- *)

let FAREY_UNIT = prove
 (`!n x. x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n}
         ==> sum {k | k IN 1..n /\ integer(&k * x)}
                 (\k. sum (1..n DIV k) mobius) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC o
    MATCH_MP FAREY_DENOMINATOR) THEN
  ASM_SIMP_TAC[SUM_RESTRICT_SET; SUM_MULTIPLES; LE_1; GSYM DIV_DIV;
               FAREY_MERTENS_DIV_SUM; LE_RDIV_EQ; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_SUM: the sum of h over the Farey fractions of order n is the sum    *)
(* over k <= n of M(n div k) times the sum of h(j/k) over j <= k, for every  *)
(* real function h. Both are the sum of M(n div k) h(x) over the pairs of a  *)
(* Farey fraction x and a k <= n such that k x is an integer                 *)
(* (SUM_SUM_RESTRICT): over k first by FAREY_UNIT, over x first by           *)
(* FAREY_MULTIPLES.                                                          *)
(* ------------------------------------------------------------------------- *)

let FAREY_SUM = prove
 (`!n h. sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} h =
         sum (1..n) (\k. sum (1..n DIV k) mobius *
                         sum (1..k) (\j. h(&j / &k)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\(x:real) (k:num). integer(&k * x)`;
    `\(x:real) (k:num). sum (1..n DIV k) mobius * (h:real->real) x`;
    `{&a / &q | 1 <= a /\ a <= q /\ q <= n}`; `1..n`] SUM_SUM_RESTRICT) THEN
  REWRITE_TAC[FINITE_NUMSEG; FAREY_FINITE; SUM_RMUL; SUM_LMUL] THEN
  MATCH_MP_TAC(MESON[]
   `a:real = a' /\ b':real = b ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[FAREY_UNIT; REAL_MUL_LID];
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[GSYM FAREY_MULTIPLES]]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_COS_ROOT_SUM: the sum of cos(2 pi j/k) over 1 <= j <= k is 1 for    *)
(* k = 1 and 0 otherwise. The sum over 0 <= j < k is the real part of the    *)
(* sum of the k-th roots of unity (VSUM_COMPLEX_ROOT_UNITY), and the terms   *)
(* j = 0 and j = k are both 1.                                               *)
(* ------------------------------------------------------------------------- *)

let FAREY_COS_ROOT_SUM = prove
 (`!k. sum (1..k) (\j. cos(&2 * pi * &j / &k)) = if k = 1 then &1 else &0`,
  GEN_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `1`] VSUM_COMPLEX_ROOT_UNITY) THEN
  REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  SIMP_TAC[RE_VSUM; FINITE_NUMSEG_LT; GSYM CEXP_N; RE_CEXP] THEN
  REWRITE_TAC[RE_MUL_CX; RE_MUL_II; IM_MUL_CX; IM_MUL_II; RE_CX; IM_CX;
              RE_II; IM_II; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0;
              REAL_MUL_LID; REAL_MUL_RID] THEN
  REWRITE_TAC[MESON[RE_CX]
               `Re(if b then Cx x else Cx y) = if b then x else y`;
              REAL_ARITH `x * &2 * pi * &1 / k = &2 * pi * x / k`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[NUMSEG_LT] THEN
  MP_TAC(ISPECL [`\j. cos(&2 * pi * &j / &k)`; `0`; `k:num`]
    SUM_CLAUSES_RIGHT) THEN
  ASM_SIMP_TAC[LE_0; LE_1; MATCH_MP SUM_CLAUSES_LEFT (SPEC_ALL LE_0);
               ADD_CLAUSES; REAL_DIV_REFL; REAL_OF_NUM_EQ;
               REAL_ARITH `&0 / x = &0`; REAL_MUL_RZERO; REAL_MUL_RID;
               COS_0; COS_NPI] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `&1 + a = (&1 + b) + &1 <=> a = &1 + b`]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_COS_SUM: the sum of cos(2 pi x) over the Farey fractions x of order *)
(* n is the Mertens function M(n): of FAREY_SUM the term k = 1 alone is      *)
(* left. FAREY_COS_BOUND: so it is O(n^(1/2 + e)) for every e > 0, by the    *)
(* Riemann hypothesis (MERTENS_FUNCTION_BOUND_NUM).                          *)
(* ------------------------------------------------------------------------- *)

let FAREY_COS_SUM = prove
 (`!n. sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} (\x. cos(&2 * pi * x)) =
       sum (1..n) mobius`,
  GEN_TAC THEN REWRITE_TAC[FAREY_SUM; FAREY_COS_ROOT_SUM] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT; LE_1; DIV_1; REAL_MUL_RID;
               REAL_ARITH `a + b = a <=> b = &0`] THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
  SIMP_TAC[ARITH_RULE `1 + 1 <= k ==> ~(k = 1)`; REAL_MUL_RZERO]);;

let FAREY_COS_BOUND = prove
 (`!e. &0 < e
       ==> ?C. !n. abs(sum {&a / &q | 1 <= a /\ a <= q /\ q <= n}
                           (\x. cos(&2 * pi * x)))
                   <= C * &n rpow (&1 / &2 + e)`,
  REWRITE_TAC[FAREY_COS_SUM; MERTENS_FUNCTION_BOUND_NUM]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_FLOOR_COUNT: for 0 <= t <= 1 the number of the j <= k with          *)
(* j/k <= t is the integer part of k t: with m that integer part, j/k <= t   *)
(* exactly if j <= m, and m <= k.                                            *)
(* ------------------------------------------------------------------------- *)

let FAREY_FLOOR_COUNT = prove
 (`!k t. &0 <= t /\ t <= &1
         ==> sum (1..k) (\j. if &j / &k <= t then &1 else &0) =
             floor(&k * t)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_LZERO; FLOOR_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. floor(&k * t) = &m /\ m <= k /\ !j. &j / &k <= t <=> j <= m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &k /\ &0 <= &k * t /\ &k * t <= &k * &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_LE_MUL; REAL_POS;
                   REAL_LE_LMUL];
      ASM_SMT_TAC[FLOOR_POS; FLOOR; REAL_LE_FLOOR; CONJUNCT1 INTEGER_CLOSED;
                  REAL_OF_NUM_LE; REAL_LE_LDIV_EQ; REAL_MUL_SYM;
                  REAL_MUL_RID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN `{j | j IN 1..k /\ j <= m} = 1..m` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
    REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_CARD: the number of the Farey fractions of order n is the sum of    *)
(* M(n div k) k over k <= n (FAREY_SUM for the function 1). FAREY_COUNT:     *)
(* for 0 <= t <= 1 the number of the Farey fractions x <= t, minus t times   *)
(* the number of all, is minus the sum of M(n div k) frac(k t) over k <= n   *)
(* (FAREY_SUM for the function that is 1 at the x <= t and 0 elsewhere).     *)
(* ------------------------------------------------------------------------- *)

let FAREY_CARD = prove
 (`!n. &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) =
       sum (1..n) (\k. sum (1..n DIV k) mobius * &k)`,
  GEN_TAC THEN SIMP_TAC[CARD_EQ_SUM; FAREY_FINITE] THEN
  REWRITE_TAC[FAREY_SUM; SUM_CONST_NUMSEG; ADD_SUB; REAL_MUL_RID]);;

let FAREY_COUNT = prove
 (`!n t. &0 <= t /\ t <= &1
         ==> &(CARD {x | x IN {&a / &q | 1 <= a /\ a <= q /\ q <= n} /\
                         x <= t}) -
             &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) * t =
             --sum (1..n) (\k. sum (1..n DIV k) mobius * frac(&k * t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAREY_CARD] THEN
  SIMP_TAC[CARD_EQ_SUM; FINITE_RESTRICT; FAREY_FINITE] THEN
  REWRITE_TAC[SUM_RESTRICT_SET; FAREY_SUM] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM SUM_RMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUM_SUB_NUMSEG] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM SUM_NEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FAREY_FLOOR_COUNT; FRAC_FLOOR] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* FAREY_SUM_FRACTIONS: for n >= 1 the sum of the Farey fractions of order   *)
(* n is half their number plus 1/2: FAREY_SUM for h(x) = x, where the sum    *)
(* of the j/k over j <= k is (k + 1) / 2 (SUM_NUMBERS), with FAREY_CARD and  *)
(* FAREY_MERTENS_DIV_SUM.                                                    *)
(* ------------------------------------------------------------------------- *)

let FAREY_SUM_FRACTIONS = prove
 (`!n. 1 <= n
       ==> sum {&a / &q | 1 <= a /\ a <= q /\ q <= n} (\x. x) =
           (&(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) + &1) / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` FAREY_MERTENS_DIV_SUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FAREY_CARD; FAREY_SUM; GSYM SUM_ADD_NUMSEG] THEN
  GEN_REWRITE_TAC RAND_CONV [real_div] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[real_div; SUM_RMUL] THEN MP_TAC(SPEC `k:num` SUM_NUMBERS) THEN
  REWRITE_TAC[MATCH_MP SUM_CLAUSES_LEFT (SPEC `k:num` LE_0); ADD_CLAUSES;
              REAL_ADD_LID; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(&k = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_CARD_SQUARES: with m the number of the Farey fractions of order     *)
(* n >= 1, 2 m - 1 is the sum of mu(l) (n div l)^2 over l <= n: by           *)
(* FAREY_CARD and FAREY_MERTENS_DIV_SUM it is the sum of                     *)
(* M(n div k) (2 k - 1) over k <= n, that is, of mu(l) (2 k - 1) over the    *)
(* pairs with k l <= n (FAREY_HYPERBOLA), and the sum of the first j odd     *)
(* numbers is j^2 (FAREY_ODD_SUM, from SUM_NUMBERS).                         *)
(* ------------------------------------------------------------------------- *)

let FAREY_ODD_SUM = prove
 (`!j. sum (1..j) (\k. &2 * &k - &1) = &j pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `j:num` SUM_NUMBERS) THEN
  REWRITE_TAC[MATCH_MP SUM_CLAUSES_LEFT (SPEC `j:num` LE_0); ADD_CLAUSES;
              REAL_ADD_LID; SUM_SUB_NUMSEG; SUM_LMUL; SUM_CONST_NUMSEG;
              ADD_SUB; ETA_AX] THEN
  REAL_ARITH_TAC);;

let FAREY_CARD_SQUARES = prove
 (`!n. 1 <= n
       ==> &2 * &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n}) - &1 =
           sum (1..n) (\l. mobius l * &(n DIV l) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` FAREY_MERTENS_DIV_SUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FAREY_CARD] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM SUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `sum (1..n) (\k. (&2 * &k - &1) * sum (1..n DIV k) mobius)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [FAREY_HYPERBOLA] THEN
    REWRITE_TAC[FAREY_ODD_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* FAREY_CARD_LOWER: the number m of the Farey fractions of order n is at    *)
(* least n^2 / 8. In FAREY_CARD_SQUARES the term l = 1 is n^2, the others    *)
(* are at most (n / l)^2 in absolute value, and the sum of the 1 / l^2 over  *)
(* 2 <= l <= n is at most 1/4 + 1/2 (FAREY_INV_SQUARES), so that             *)
(* 2 m - 1 >= n^2 / 4.                                                       *)
(* ------------------------------------------------------------------------- *)

let FAREY_INV_SQUARES = prove
 (`!n. sum (2..n) (\k. inv(&k pow 2)) <= &3 / &4`,
  GEN_TAC THEN ASM_CASES_TAC `2 <= n` THENL
   [ASM_SIMP_TAC[SUM_CLAUSES_LEFT] THEN
    MP_TAC(SPECL [`2`; `n:num`] SUM_INV_SQUARE_TAIL) THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `~(2 <= n) ==> n < 2`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let FAREY_CARD_LOWER = prove
 (`!n. &n pow 2 <= &8 * &(CARD {&a / &q | 1 <= a /\ a <= q /\ q <= n})`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` FAREY_CARD_SQUARES) THEN
  ASM_SIMP_TAC[LE_1; SUM_CLAUSES_LEFT; MOBIUS_1; DIV_1; REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs s <= &3 / &4 * n2
    ==> &2 * m - &1 = n2 + s ==> n2 <= &8 * m`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (2..n) (\k. &n pow 2 * inv(&k pow 2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * (&n / &l) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_ABS_POS; REAL_ABS_MOBIUS; REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
      ASM_SIMP_TAC[GSYM FLOOR_DIV_DIV; FLOOR;
                   ARITH_RULE `2 <= l ==> ~(l = 0)`];
      REWRITE_TAC[REAL_MUL_LID; real_div; REAL_POW_MUL; REAL_POW_INV;
                  REAL_LE_REFL]];
    REWRITE_TAC[SUM_LMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[FAREY_INV_SQUARES; REAL_LE_POW_2]]);;

prioritize_real();;
prioritize_num();;
