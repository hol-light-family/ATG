(* ========================================================================= *)
(* The least primitive root of a prime: by the generalized Riemann           *)
(* hypothesis every prime p has a primitive root, and a prime one, that is   *)
(* at most C (omega(p - 1) + 1)^6 log(p)^2, hence at most C log(p)^8.        *)
(*                                                                           *)
(*   LEAST_PRIMITIVE_ROOT_OMEGA                                              *)
(*     |- ?C. !p. prime p                                                    *)
(*                ==> ?g. prime g /\                                         *)
(*                        &g <= C *                                          *)
(*                              (&(CARD {l | prime l /\ l divides p - 1}) +  *)
(*                               &1) pow 6 *                                 *)
(*                              log(&p) pow 2 /\                             *)
(*                        order p g = p - 1                                  *)
(*   LEAST_PRIME_PRIMITIVE_ROOT                                              *)
(*     |- ?C. !p. prime p                                                    *)
(*                ==> ?g. prime g /\ &g <= C * log(&p) pow 8 /\              *)
(*                        order p g = p - 1                                  *)
(*   LEAST_PRIMITIVE_ROOT                                                    *)
(*     |- ?C. !p. prime p                                                    *)
(*                ==> ?g. 0 < g /\ g < p /\ &g <= C * log(&p) pow 8 /\       *)
(*                        order p g = p - 1                                  *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that every prime p has  *)
(* a prime primitive root g <= C (omega(p - 1) + 1)^6 log(p)^2, where        *)
(* omega(p - 1) is the number of the primes that divide p - 1. As            *)
(* omega(p - 1) <= log(p) / log 2, such a g is at most C' log(p)^8, and its  *)
(* remainder modulo p is a primitive root below p with the same bound.       *)
(* Y. Wang proved under the generalized Riemann hypothesis that the least    *)
(* primitive root of p is O(omega(p - 1)^6 log(p)^2) ("On the least          *)
(* primitive root of a prime", 1959), and V. Shoup that it is                *)
(* O(omega^4 (log omega + 1)^4 log(p)^2) ("Searching for primitive roots in  *)
(* finite fields", 1992); the form with a prime primitive root is what the   *)
(* argument gives, since it counts with von Mangoldt's function. The         *)
(* generalized Riemann hypothesis for Dirichlet L-functions is a theorem of  *)
(* this repository (ERH_GRH_DIRICHLET_L_CRITICAL_LINE, RH/grh_main.ml), so   *)
(* the statements have no hypothesis. In the statements:                     *)
(*                                                                           *)
(* - order p g (Library/pocklington.ml of HOL Light) is the order of g       *)
(*   modulo p: the least k >= 1 with g^k == 1 (mod p) if g is prime to p,    *)
(*   and 0 if not. So order p g = p - 1 says that g is a primitive root      *)
(*   modulo p, in the words of PRIMITIVE_ROOT_MODULO_PRIME of                *)
(*   Library/primitive.ml.                                                   *)
(* - CARD {l | prime l /\ l divides p - 1} is omega(p - 1). For p = 2 the    *)
(*   set is empty.                                                           *)
(* - & embeds the natural numbers in the real numbers; log is the natural    *)
(*   logarithm. No value is given for the constants. The first two           *)
(*   statements have no "g < p": the least prime primitive root of 2 is 3.   *)
(*                                                                           *)
(* The route. Let p be a prime, x >= 1 and w(n) = Lambda(n) (1 - n/x) for    *)
(* n <= x, where Lambda is von Mangoldt's function (mangoldt of              *)
(* Examples/mangoldt.ml). For d | p - 1 let S(d) be the sum of w(n) over     *)
(* the n <= x prime to p that are d-th power residues modulo p.              *)
(* Extras/power_residue_sums.ml has two facts. A number n prime to p is a    *)
(* primitive root modulo p exactly if it is an l-th power residue for no     *)
(* prime l that divides p - 1 (PRS_PRIMITIVE_ROOT_CRITERION). And            *)
(*     |S(d) - x / (2 d)| <= C3 sqrt(x) log(2 p)    for every d | p - 1      *)
(* (PRS_POWER_RESIDUE_SUM): this is where the generalized Riemann            *)
(* hypothesis is used, for the d characters modulo p that are 1 at the d-th  *)
(* powers. So the sum of w over the primitive roots n <= x is what is left   *)
(* of S(1) when the l-th power residues are taken away for every prime       *)
(* l | p - 1. Inclusion and exclusion over all the products of these primes  *)
(* has 2^omega(p - 1) remainders, too many. Here the primes l are split at   *)
(* a point z:                                                                *)
(*                                                                           *)
(* - The primes l < z are sifted by the linear sieve of HOL Light: the       *)
(*   theorem of Jurkat and Richert for Rosser's sieve (JURKAT_RICHERT of     *)
(*   Sieve/jurkat.ml), which bounds from below the sum of the weights a(m)   *)
(*   of the m in a finite set A that no prime below z divides. To n attach   *)
(*   N(n), the product of the primes l < z that divide p - 1 and of which n  *)
(*   is an l-th power residue; let A be the set of the N(n) and a(m) the     *)
(*   sum of the w(n) with N(n) = m (PROOT_IMAGE_SEQUENCE). For a set t of    *)
(*   primes below z, the sum of a(m) over the m that all of t divide is      *)
(*   S(d), d the product of t, if all of t divide p - 1, and 0 if not: a     *)
(*   number prime to p is a d-th power residue exactly if it is an l-th      *)
(*   power residue for every l in t (PROOT_RESIDUE_NPRODUCT). With the       *)
(*   density g(l) = 1/l at the primes l | p - 1, g = 0 at the other primes,  *)
(*   and X = x/2, the remainders of the sieve are those of the sums S(d),    *)
(*   at most C3 sqrt(x) log(2 p) each (PROOT_REMAINDER). As g(l) <= 1/l,     *)
(*   the sieve has dimension one with an absolute constant (PROOT_DIMENSION, *)
(*   from Mertens's theorem MERTENS_PRODUCT_LOG of Sieve/primes.ml), and     *)
(*   the product V(z) of the 1 - g(l), l < z, is at least c1 / log z         *)
(*   (PROOT_DENSITY_LOWER). At the level D = z^(5/2) the lower function of   *)
(*   the sieve is f(5/2) = A log(3/2) / (5/2) >= 2/5                         *)
(*   (SIEVE_LOWER_24_EXPLICIT, SIEVE_A_GE_3 of Sieve/dde.ml), so there are   *)
(*   absolute constants w0 and c with (PROOT_LINEAR_SIEVE)                   *)
(*       the sum of a(m) over the m that no prime below z divides            *)
(*         >= c X V(z) - the sum of the remainders          for z >= w0,     *)
(*   where the remainders belong to the sets t of primes below z with        *)
(*   product below z^(5/2) P, P the product of the primes below w0: at most  *)
(*   z^(5/2) P sets (PROOT_CARD_PRODUCTS). This is PROOT_SIFTED_LOWER:       *)
(*       the sum of w(n) over the n <= x prime to p that are l-th power      *)
(*       residues for no prime l < z, l | p - 1                              *)
(*         >= c' x / log z - C' z^(5/2) sqrt(x) log(2 p).                    *)
(* - The primes l >= z that divide p - 1 are taken away one at a time: the   *)
(*   sum of w over the l-th power residues is                                *)
(*   S(l) <= x / (2 z) + C3 sqrt(x) log(2 p), and there are at most          *)
(*   r = omega(p - 1) such primes (PROOT_LARGE_PRIMES).                      *)
(*                                                                           *)
(* Together: the sum of w over the primitive roots n <= x is at least        *)
(*     x (c' / log z - r / (2 z)) - (C' z^(5/2) + r C3) sqrt(x) log(2 p).    *)
(* With k = r + 1 and z = E k (1 + log k), E a large absolute constant, one  *)
(* has z >= w0, (1/c' + 2) k log z <= z and z^5 log(z)^2 <= B k^6            *)
(* (PROOT_CHOICE; (1 + log k)^7 <= 7^7 k). Then r / (2 z) <= c' / (2 log z)  *)
(* and r <= z <= z^(5/2), and the sum is positive as soon as                 *)
(* sqrt(x) > D z^(5/2) log z log(2 p), D = 2 (C' + C3) / c', which holds     *)
(* for x >= (D^2 |B| + 1) k^6 log(2 p)^2 (PROOT_THRESHOLD,                   *)
(* PROOT_WEIGHTED_POSITIVE). A positive sum has a term that is not 0: a      *)
(* power l^j <= x of a prime l that is a primitive root modulo p, and then   *)
(* l is one (PROOT_PRIME_POWER). As log(2 p) <= 2 log p, this is             *)
(* LEAST_PRIMITIVE_ROOT_OMEGA; with k <= 2 log(p) / log 2 (OMEGA_LE_LOG of   *)
(* Sieve/nt.ml) it gives LEAST_PRIME_PRIMITIVE_ROOT, and the remainder of g  *)
(* modulo p gives LEAST_PRIMITIVE_ROOT.                                      *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   PROOT_INV_PRIME          1/p <= 1/2 for a prime p                       *)
(*   PROOT_DIMENSION          the dimension condition of the linear sieve    *)
(*                            for every density 0 <= g(p) <= 1/p             *)
(*   PROOT_DENSITY_LOWER      the product of the 1 - g(p), p < z, is at      *)
(*                            least c / log z                                *)
(*   PROOT_LINEAR_SIEVE       the lower bound of the linear sieve at the     *)
(*                            level z^(5/2) for such a density               *)
(*   PROOT_FIBRE_SUM          a sum over an image, taken fibre by fibre      *)
(*   PROOT_IMAGE_SEQUENCE     sifted and sieve_count for the weights of a    *)
(*                            map N on a finite set                          *)
(*   PROOT_RESIDUE_NPRODUCT   the d-th power residues, d a product of        *)
(*                            distinct primes l, are the numbers that are    *)
(*                            l-th power residues for every l                *)
(*   PROOT_CARD_PRODUCTS      at most M sets of primes have a product        *)
(*                            below M                                        *)
(*   PROOT_WEIGHTS            the weights Lambda(n) (1 - n/x) are finitely   *)
(*                            many and not negative                          *)
(*   PROOT_REMAINDER          the remainders of the sieve                    *)
(*   PROOT_SIFTED_LOWER       the sum over the n that are l-th power         *)
(*                            residues for no prime l < z, l | p - 1         *)
(*   PROOT_LARGE_PRIMES       the primes l >= z, one at a time               *)
(*   PROOT_CHOICE             the choice of z                                *)
(*   PROOT_THRESHOLD          the inequality of real numbers behind          *)
(*                            PROOT_WEIGHTED_POSITIVE                        *)
(*   PROOT_WEIGHTED_POSITIVE  the weighted sum over the primitive roots up   *)
(*                            to C (omega(p - 1) + 1)^6 log(2 p)^2 is        *)
(*                            positive                                       *)
(*   PROOT_PRIME_POWER        if a power of q is a primitive root, so is q   *)
(*                                                                           *)
(* Needs: Extras/power_residue_sums.ml (PRS_PRIMITIVE_ROOT_CRITERION,        *)
(* PRS_POWER_RESIDUE_SUM). Of HOL Light: Sieve/primes.ml                     *)
(* (MERTENS_PRODUCT_LOG, LOG_ONE_MINUS_BOUNDS, FINITE_PRIMES_LT),            *)
(* Sieve/sieve.ml (sifted, sieve_count), Sieve/linear.ml (sieve_f),          *)
(* Sieve/jurkat.ml (sieve_primes, IN_SIEVE_PRIMES, FINITE_SIEVE_PRIMES,      *)
(* JURKAT_RICHERT), Sieve/dde.ml (sieve_A, SIEVE_A_GE_3,                     *)
(* SIEVE_LOWER_24_EXPLICIT) and Sieve/pairs_sieve.ml                         *)
(* (PRIME_DIVIDES_NPRODUCT_PRIMES, NPRODUCT_PRIMES_INJ, FINITE_NUM_RANGE,    *)
(* CARD_NUM_RANGE_LE), which the proofs of the Riemann hypotheses do not     *)
(* load; and Sieve/nt.ml (COPRIME_PRIME_NPRODUCT,                            *)
(* PRIMES_DIVIDE_IFF_NPRODUCT, FINITE_PRIME_DIVISORS, OMEGA_LE_LOG,          *)
(* EXP_GE_POW, FINITE_NUM_RANGE_LE, LOG_2_LOWER), Examples/mangoldt.ml       *)
(* (mangoldt, MANGOLDT_POS_LE), Library/prime.ml (COPRIME_REXP,              *)
(* PRIME_GE_2), Library/pocklington.ml (order, ORDER_EQ_0, ORDER_EXP_GEN,    *)
(* ORDER_DIVIDES_PHI, ORDER_MOD, PHI_PRIME), Library/primitive.ml            *)
(* (POWER_RESIDUE_MODULO_PRIMITIVE_ORDER, PRIMITIVE_ROOT_MODULO_PRIME) and   *)
(* Multivariate/transcendentals.ml (log, rpow, LOG_MUL, LOG_POS,             *)
(* LOG_MONO_LE_IMP, LOG_RPOW, RPOW_POW, RPOW_RPOW, RPOW_LE2) with the files  *)
(* below it, which they load. Priority: real.                                *)
(* ========================================================================= *)

(* The file on the power residues comes first: it reads the proof of the     *)
(* generalized Riemann hypothesis and with it Multivariate/make_complex.ml   *)
(* of HOL Light, which must be read before the files that need parts of it.  *)

type_invention_error := false;;
needs "Extras/power_residue_sums.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "Sieve/nt.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
type_invention_error := false;;
needs "Sieve/sieve.ml";;
type_invention_error := false;;
needs "Sieve/linear.ml";;
type_invention_error := false;;
needs "Sieve/jurkat.ml";;
type_invention_error := false;;
needs "Sieve/dde.ml";;
type_invention_error := false;;
needs "Sieve/pairs_sieve.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* PROOT_INV_PRIME: 1/p <= 1/2 for a prime p.                                *)
(* ------------------------------------------------------------------------- *)

let PROOT_INV_PRIME = prove
 (`!p. prime p ==> inv(&p) <= &1 / &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ARITH `&1 / &2 = inv(&2)`] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT; ARITH] THEN
  ASM_SIMP_TAC[PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_DIMENSION: the dimension condition of JURKAT_RICHERT, with one      *)
(* constant L for every density g with 0 <= g(p) <= 1/p at the primes: for   *)
(* 2 <= u <= v the inverse of the product of the 1 - g(p) over the primes    *)
(* u <= p < v is at most (log v / log u) (1 + L / log u). The product is at  *)
(* least that of the 1 - 1/p, whose inverse is the exponential of the sum    *)
(* of the -log(1 - 1/p), at most log log v - log log u + M / log u with      *)
(* M = |C|, C the constant of MERTENS_PRODUCT_LOG. As a = M / log u is       *)
(* between 0 and M / log 2 and exp(a) <= 1 + a exp(a), L = M exp(M / log 2)  *)
(* serves. (The argument of SQP_G_DIMENSION of Sieve/square_plus_one.ml,     *)
(* for another density.)                                                     *)
(* ------------------------------------------------------------------------- *)

let PROOT_DIMENSION = prove
 (`?L. &0 <= L /\
       !g. (!p. prime p ==> &0 <= g p /\ g p <= inv(&p))
           ==> !u v. &2 <= u /\ u <= v
                     ==> inv(product (sieve_primes u v) (\p. &1 - g p)) <=
                         log v / log u * (&1 + L / log u)`,
  X_CHOOSE_TAC `C:real` MERTENS_PRODUCT_LOG THEN
  ABBREV_TAC `M = abs C` THEN EXISTS_TAC `M * exp(M / log(&2))` THEN
  SUBGOAL_THEN `&0 <= M /\ &0 < log(&2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `g:num->real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log u /\ log(&2) <= log u /\ &0 < log v`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN sieve_primes u v
        ==> &0 < &1 - inv(&p) /\ &1 - inv(&p) <= &1 - g p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_SIEVE_PRIMES] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    MP_TAC(SPEC `p:num` PROOT_INV_PRIME) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(product (sieve_primes u v) (\p. &1 - inv(&p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LT; MATCH_MP_TAC PRODUCT_LE] THEN
    ASM_SIMP_TAC[FINITE_SIEVE_PRIMES; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(product (sieve_primes u v) (\p. &1 - inv(&p))) =
    exp(sum (sieve_primes u v) (\p. --log(&1 - inv(&p))))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM PRODUCT_INV; REAL_EXP_SUM; FINITE_SIEVE_PRIMES] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EXP_LOG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(log(log v) - log(log u) + M / log u)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `v:real`]) THEN
    ASM_REWRITE_TAC[sieve_primes] THEN
    SUBGOAL_THEN `C / log u <= M / log u` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN EXPAND_TAC "M" THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_EXP_ADD; REAL_EXP_SUB; EXP_LOG] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= M / log u /\ M / log u <= M / log(&2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M * exp(M / log(&2))) / log u = M / log u * exp(M / log(&2))`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = M / log u` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 + a * exp a` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(&1 + --a) * exp a <= inv(exp a) * exp a` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_NEG; REAL_EXP_LE_X];
      SIMP_TAC[REAL_MUL_LINV; REAL_EXP_NZ] THEN REAL_ARITH_TAC];
    REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_DENSITY_LOWER: for such a density and z >= 2 the product V(z) of    *)
(* the 1 - g(p) over the primes p < z is at least c / log z. This is         *)
(* PROOT_DIMENSION at u = 2, v = z: 1 / V(z) <= (log z / log 2) (1 + L /     *)
(* log 2), so c = log 2 / (1 + L / log 2) serves.                            *)
(* ------------------------------------------------------------------------- *)

let PROOT_DENSITY_LOWER = prove
 (`?c. &0 < c /\
       !g z. (!p. prime p ==> &0 <= g p /\ g p <= inv(&p)) /\ &2 <= z
             ==> c / log z <= product {p | prime p /\ &p < z} (\p. &1 - g p)`,
  X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC PROOT_DIMENSION THEN
  SUBGOAL_THEN `&0 < log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + L / log(&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `log(&2) / (&1 + L / log(&2))` THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log z` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:num->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`&2`; `z:real`]) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  SUBGOAL_THEN `sieve_primes (&2) z = {p | prime p /\ &p < z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[sieve_primes; EXTENSION; IN_ELIM_THM; REAL_OF_NUM_LE] THEN
    MESON_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < product {p | prime p /\ &p < z} (\p. &1 - g p)`
  MP_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN
    REWRITE_TAC[FINITE_PRIMES_LT; IN_ELIM_THM] THEN X_GEN_TAC `p:num` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    MP_TAC(SPEC `p:num` PROOT_INV_PRIME) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`product {p | prime p /\ &p < z} (\p. &1 - g p)`,`V:real`) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(log z / log(&2) * (&1 + L / log(&2)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MAP_EVERY UNDISCH_TAC
     [`&0 < log z`; `&0 < log(&2)`; `&0 < &1 + L / log(&2)`] THEN
    CONV_TAC REAL_FIELD;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_LINEAR_SIEVE: the lower bound of the linear sieve as it is used     *)
(* here. There are w >= 2 and c > 0 such that for every density g with       *)
(* 0 <= g(p) <= 1/p, every finite set A of natural numbers with weights      *)
(* a(n) >= 0, every X >= 0 and every z >= w                                  *)
(*     c X V(z) - (the sum of |sieve_count A a t - X prod_t g| over the      *)
(*     sets t of primes below z with product below z^(5/2) P(w))             *)
(*       <= sifted A a {primes below z},                                     *)
(* where P(w) is the product of the primes below w, sieve_count A a t is     *)
(* the sum of a(n) over the n in A that every prime of t divides, and        *)
(* sifted A a s the sum over the n that no prime of s divides. This is       *)
(* JURKAT_RICHERT for the constant L of PROOT_DIMENSION, e = 1/5 and         *)
(* D = z^(5/2), so that log D / log z = 5/2: by SIEVE_LOWER_24_EXPLICIT and  *)
(* SIEVE_A_GE_3 the lower function is f(5/2) = A log(3/2) / (5/2) with       *)
(* A >= 3, and log(3/2) = -log(1 - 1/3) >= 1/3 (LOG_ONE_MINUS_BOUNDS), so    *)
(* f(5/2) - e >= 1/5 = c.                                                    *)
(* ------------------------------------------------------------------------- *)

let PROOT_LINEAR_SIEVE = prove
 (`?w c. &2 <= w /\ &0 < c /\
         !g. (!p. prime p ==> &0 <= g p /\ g p <= inv(&p))
             ==> !A a X z.
                   FINITE A /\ (!n. n IN A ==> &0 <= a n) /\ &0 <= X /\ w <= z
                   ==> c * X * product {p | prime p /\ &p < z} (\p. &1 - g p) -
                       sum {t | t SUBSET {p | prime p /\ &p < z} /\
                                &(nproduct t (\p. p)) <
                                z rpow (&5 / &2) *
                                &(nproduct {p | prime p /\ &p < w} (\p. p))}
                           (\t. abs(sieve_count A a t - X * product t g))
                       <= sifted A a {p | prime p /\ &p < z}`,
  X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC PROOT_DIMENSION THEN
  MP_TAC(SPECL [`L:real`; `&1 / &5`] JURKAT_RICHERT) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < &1 / &5`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:real` THEN STRIP_TAC THEN
  EXISTS_TAC `&1 / &5` THEN ASM_REWRITE_TAC[REAL_ARITH `&0 < &1 / &5`] THEN
  X_GEN_TAC `g:num->real` THEN DISCH_THEN(LABEL_TAC "g") THEN
  MAP_EVERY X_GEN_TAC [`A:num->bool`; `a:num->real`; `X:real`; `z:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> &0 <= g p /\ g p < &1` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "g" (fun th -> MP_TAC(MATCH_MP th (ASSUME `prime p`))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROOT_INV_PRIME) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < z /\ &0 < log z` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC LOG_POS_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:num->real` o
    check (free_in `w:real` o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`A:num->bool`; `a:num->real`; `X:real`; `z rpow (&5 / &2)`; `z:real`]) THEN
  ASM_SIMP_TAC[RPOW_POS_LT; LOG_RPOW] THEN
  SUBGOAL_THEN `(&5 / &2 * log z) / log z = &5 / &2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < log z` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b - r <= x ==> a - r <= x`) THEN
  SUBGOAL_THEN `&2 / &5 <= sieve_f(&5 / &2)` ASSUME_TAC THENL
   [SIMP_TAC[SIEVE_LOWER_24_EXPLICIT; REAL_ARITH
     `&2 <= &5 / &2 /\ &5 / &2 <= &4`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN `&3 * &1 / &3 <= sieve_A * log(&3 / &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[SIEVE_A_GE_3] THEN
      MP_TAC(SPEC `&1 / &3` LOG_ONE_MINUS_BOUNDS) THEN
      MP_TAC(SPEC `&2 / &3` LOG_INV) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 / &5 * X * V <= X * V * f <=>
                          (X * V) * &1 / &5 <= (X * V) * f`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN
    REWRITE_TAC[FINITE_PRIMES_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[REAL_ARITH `g < &1 ==> &0 <= &1 - g`];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_FIBRE_SUM: for a map N on a finite set B, weights w on B and a      *)
(* property Q of the values, the sum over the values m = N(n) with Q(m) of   *)
(* the sums of w over the fibres {n in B | N(n) = m} is the sum of w over    *)
(* the n in B with Q(N(n)) (SUM_IMAGE_GEN).                                  *)
(* ------------------------------------------------------------------------- *)

let PROOT_FIBRE_SUM = prove
 (`!B (N:A->C) w Q.
         FINITE B
         ==> sum {m | m IN IMAGE N B /\ Q m}
                 (\m. sum {n | n IN B /\ N n = m} w) =
             sum {n | n IN B /\ Q(N n)} w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{m | m IN IMAGE (N:A->C) B /\ Q m} = IMAGE N {n | n IN B /\ Q(N n)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:A->C`; `w:A->real`; `{n:A | n IN B /\ Q(N n:C)}`]
    SUM_IMAGE_GEN) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_IMAGE_SEQUENCE: so for the set A = N(B) with the weights            *)
(* a(m) = the sum of w over the fibre of m, sifted A a s is the sum of w     *)
(* over the n in B with N(n) divisible by no prime of s, and                 *)
(* sieve_count A a t the sum of w over the n in B with N(n) divisible by     *)
(* every prime of t.                                                         *)
(* ------------------------------------------------------------------------- *)

let PROOT_IMAGE_SEQUENCE = prove
 (`!B (N:A->num) w.
        FINITE B
        ==> (!s. sifted (IMAGE N B) (\m. sum {n | n IN B /\ N n = m} w) s =
                 sum {n | n IN B /\ !q. q IN s ==> ~(q divides N n)} w) /\
            (!t. sieve_count (IMAGE N B)
                             (\m. sum {n | n IN B /\ N n = m} w) t =
                 sum {n | n IN B /\ !q. q IN t ==> q divides N n} w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sifted; sieve_count] THENL
   [MP_TAC(ISPECL [`B:A->bool`; `N:A->num`; `w:A->real`;
                   `\m:num. !q. q IN s ==> ~(q divides m)`] PROOT_FIBRE_SUM);
    MP_TAC(ISPECL [`B:A->bool`; `N:A->num`; `w:A->real`;
                   `\m:num. !q. q IN t ==> q divides m`] PROOT_FIBRE_SUM)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_RESIDUE_NPRODUCT: for a prime p, a finite set t of primes and n     *)
(* prime to p, n is congruent to a d-th power modulo p, d the product of t,  *)
(* exactly if it is congruent to an l-th power for every l in t. For n is    *)
(* congruent to a k-th power exactly if gcd(k,p - 1) divides the index       *)
(* (p - 1) / order p n (POWER_RESIDUE_MODULO_PRIMITIVE_ORDER, as p has a     *)
(* primitive root: PRIMITIVE_ROOT_MODULO_PRIME), and for coprime a and b     *)
(* gcd(a b,m) divides i exactly if gcd(a,m) and gcd(b,m) do; a prime         *)
(* outside t is coprime to the product of t (COPRIME_PRIME_NPRODUCT), so     *)
(* induction over t gives the statement.                                     *)
(* ------------------------------------------------------------------------- *)

let PROOT_RESIDUE_NPRODUCT = prove
 (`!p n t. prime p /\ coprime(n,p) /\ FINITE t /\ (!l. l IN t ==> prime l)
           ==> ((?y. (y EXP (nproduct t (\l. l)) == n) (mod p)) <=>
                (!l. l IN t ==> ?y. (y EXP l == n) (mod p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  SUBGOAL_THEN
   `!k. (?y. (y EXP k == n) (mod p)) <=>
        gcd(k,p - 1) divides (p - 1) DIV order p n`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`p:num`; `n:num`; `k:num`]
      POWER_RESIDUE_MODULO_PRIMITIVE_ORDER) THEN
    ASM_SIMP_TAC[PHI_PRIME] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[COPRIME_SYM; PRIMITIVE_ROOT_MODULO_PRIME];
    ALL_TAC] THEN
  SPEC_TAC(`(p - 1) DIV order p n`,`i:num`) THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:num->bool`,`t:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `t:num->bool`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!a b m i:num. coprime(a,b)
                  ==> (gcd(a * b,m) divides i <=>
                       gcd(a,m) divides i /\ gcd(b,m) divides i)`) THEN
  MATCH_MP_TAC COPRIME_PRIME_NPRODUCT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_CARD_PRODUCTS: for a finite set s of primes and M >= 1 the subsets  *)
(* t of s with product below M are finitely many, at most M: the product is  *)
(* a one-to-one map (NPRODUCT_PRIMES_INJ) from them into the numbers b with  *)
(* 1 <= b < M (CARD_NUM_RANGE_LE). (The argument at the end of the proof of  *)
(* REMAINDER_SUM_TWO of Sieve/pairs_sieve.ml.)                               *)
(* ------------------------------------------------------------------------- *)

let PROOT_CARD_PRODUCTS = prove
 (`!s M. FINITE s /\ (!q. q IN s ==> prime q) /\ &1 <= M
         ==> FINITE {t | t SUBSET s /\ &(nproduct t (\p. p)) < M} /\
             &(CARD {t | t SUBSET s /\ &(nproduct t (\p. p)) < M}) <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = {t | t SUBSET s /\ &(nproduct t (\p. p)) < M}` THEN
  SUBGOAL_THEN `FINITE(D:(num->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{t:num->bool | t SUBSET s}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN EXPAND_TAC "D" THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD {b | 1 <= b /\ &b < M})` THEN
  ASM_SIMP_TAC[CARD_NUM_RANGE_LE; REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(IMAGE (\t. nproduct t (\p. p)) (D:(num->bool)->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NPRODUCT_PRIMES_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBSET];
    MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUM_RANGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBSET; PRIME_IMP_NZ; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_WEIGHTS: for a prime p and x >= 1 the n <= x prime to p are         *)
(* finitely many, the weights Lambda(n) (1 - n/x) of the n <= x are not      *)
(* negative, and sqrt(x) log(2 p) >= 0.                                      *)
(* ------------------------------------------------------------------------- *)

let PROOT_WEIGHTS = prove
 (`!p x. prime p /\ &1 <= x
         ==> FINITE {n | 1 <= n /\ &n <= x /\ coprime(n,p)} /\
             (!n. &n <= x ==> &0 <= mangoldt n * (&1 - &n / x)) /\
             &0 <= sqrt x * log(&2 * &p)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
    MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[MANGOLDT_POS_LE; REAL_SUB_LE] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_REMAINDER: the remainders of the sieve. There is C >= 0 such that   *)
(* for a prime p, x >= 1 and a finite set t of primes, the sum of            *)
(* Lambda(n) (1 - n/x) over the n <= x prime to p such that every l in t     *)
(* divides p - 1 and n is an l-th power residue modulo p differs from        *)
(* (x/2) prod_t g, where g(l) = 1/l if l divides p - 1 and 0 if not, by at   *)
(* most C sqrt(x) log(2 p). If every l in t divides p - 1, the product d of  *)
(* t divides p - 1 (PRIMES_DIVIDE_IFF_NPRODUCT), the n of the sum are the    *)
(* d-th power residues (PROOT_RESIDUE_NPRODUCT), (x/2) prod_t g is           *)
(* x / (2 d), and this is PRS_POWER_RESIDUE_SUM. If not, the sum is empty    *)
(* and the product is 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let PROOT_REMAINDER = prove
 (`?C. &0 <= C /\
       !p x t. prime p /\ &1 <= x /\ FINITE t /\ (!q. q IN t ==> prime q)
               ==> abs(sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
                                !q. q IN t
                                    ==> q divides p - 1 /\
                                        ?y. (y EXP q == n) (mod p)}
                           (\n. mangoldt n * (&1 - &n / x)) -
                       x / &2 *
                       product t (\q. if q divides p - 1 then inv(&q) else &0))
                   <= C * sqrt x * log(&2 * &p)`,
  X_CHOOSE_TAC `C:real` PRS_POWER_RESIDUE_SUM THEN
  EXISTS_TAC `abs C` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `x:real`; `t:num->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] PROOT_WEIGHTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_CASES_TAC `!q. q IN t ==> q divides p - 1` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:num`; `nproduct t (\l. l)`; `x:real`]) THEN
    ASM_SIMP_TAC[GSYM PRIMES_DIVIDE_IFF_NPRODUCT] THEN
    MATCH_MP_TAC(REAL_ARITH
     `s' = s /\ m' = m /\ cr <= acr
      ==> abs(s - m) <= cr ==> abs(s' - m') <= acr`) THEN
    REPEAT CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
      ASM_CASES_TAC `coprime(n,p)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`p:num`; `n:num`; `t:num->bool`]
        PROOT_RESIDUE_NPRODUCT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL; GSYM REAL_MUL_ASSOC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[ISPEC `real_of_num` PRODUCT_INV];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN
     `{n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
           !q. q IN t
               ==> q divides p - 1 /\ ?y. (y EXP q == n) (mod p)} = {} /\
      product t (\q. if q divides p - 1 then inv(&q) else &0) = &0`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[PRODUCT_EQ_0; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[SUM_CLAUSES; REAL_MUL_RZERO; REAL_SUB_REFL; REAL_ABS_NUM;
                  GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_SIFTED_LOWER: the sieve applied. There are w >= 2, c > 0 and C      *)
(* such that for a prime p, x >= 1 and z >= w the sum of                     *)
(* Lambda(n) (1 - n/x) over the n <= x prime to p that are l-th power        *)
(* residues modulo p for no prime l < z that divides p - 1 is at least       *)
(*     c x / log z - C z^(5/2) sqrt(x) log(2 p).                             *)
(* With B the set of the n <= x prime to p, wt the weight, g the density     *)
(* of PROOT_REMAINDER and N(n) the product of the primes l < z that divide   *)
(* p - 1 and of which n is an l-th power residue: a prime q < z divides      *)
(* N(n) exactly if q divides p - 1 and n is a q-th power residue             *)
(* (PRIME_DIVIDES_NPRODUCT_PRIMES). So in PROOT_LINEAR_SIEVE for the         *)
(* sequence of PROOT_IMAGE_SEQUENCE and X = x/2 the sifted sum is the sum    *)
(* of the statement, each remainder is at most C3 sqrt(x) log(2 p)           *)
(* (PROOT_REMAINDER), there are at most z^(5/2) P(w) of them                 *)
(* (PROOT_CARD_PRODUCTS), and V(z) >= c1 / log z (PROOT_DENSITY_LOWER). So   *)
(* c = c4 c1 / 2 and C = C3 P(w) serve, c4 the constant of                   *)
(* PROOT_LINEAR_SIEVE.                                                       *)
(* ------------------------------------------------------------------------- *)

let PROOT_SIFTED_LOWER = prove
 (`?w c C. &2 <= w /\ &0 < c /\
           !p x z. prime p /\ &1 <= x /\ w <= z
                   ==> c * x / log z -
                       C * z rpow (&5 / &2) * sqrt x * log(&2 * &p)
                       <= sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
                                   !l. prime l /\ l divides p - 1 /\ &l < z
                                       ==> ~(?y. (y EXP l == n) (mod p))}
                              (\n. mangoldt n * (&1 - &n / x))`,
  X_CHOOSE_THEN `w:real` (X_CHOOSE_THEN `c4:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sieve")))) PROOT_LINEAR_SIEVE THEN
  X_CHOOSE_THEN `c1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dens"))
    PROOT_DENSITY_LOWER THEN
  X_CHOOSE_THEN `C3:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rem"))
    PROOT_REMAINDER THEN
  ABBREV_TAC `Pw = &(nproduct {p | prime p /\ &p < w} (\p. p))` THEN
  SUBGOAL_THEN `&1 <= Pw` ASSUME_TAC THENL
   [EXPAND_TAC "Pw" THEN
    REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> 0 < n`] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN
    REWRITE_TAC[FINITE_PRIMES_LT; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:real`; `c4 * c1 / &2`; `C3 * Pw`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `x:real`; `z:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `g = \q. if q divides p - 1 then inv(&q) else &0` THEN
  SUBGOAL_THEN `!q. prime q ==> &0 <= g q /\ g q <= inv(&q)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_LE_INV_EQ; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] PROOT_WEIGHTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `B = {n | 1 <= n /\ &n <= x /\ coprime(n,p)}` THEN
  ABBREV_TAC `wt = \n. mangoldt n * (&1 - &n / x)` THEN
  SUBGOAL_THEN `!n:num. n IN B ==> &0 <= wt n` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "wt"] THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = \n. nproduct {q | prime q /\ &q < z /\ q divides p - 1 /\
                          ?y. (y EXP q == n) (mod p)} (\q. q)` THEN
  SUBGOAL_THEN
   `!n q. prime q /\ &q < z
          ==> (q divides N n <=>
               q divides p - 1 /\ ?y. (y EXP q == n) (mod p))`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "N" THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PRIME_DIVIDES_NPRODUCT_PRIMES o
      lhand o snd) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{q | prime q /\ &q < z}` THEN
      REWRITE_TAC[FINITE_PRIMES_LT] THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{n | n IN B /\
         !q. q IN {p | prime p /\ &p < z} ==> ~(q divides N n)} =
    {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
         !l. prime l /\ l divides p - 1 /\ &l < z
             ==> ~(?y. (y EXP l == n) (mod p))}`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    X_GEN_TAC `n:num` THEN REPLICATE_TAC 3 AP_TERM_TAC THEN
    USE_THEN "K" (fun th -> SIMP_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c4 * c1 / &2) * x / log z <=
    c4 * x / &2 * product {p | prime p /\ &p < z} (\p. &1 - g p)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(c4 * c1 / &2) * x / log z = (c4 * x / &2) * c1 / log z`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "dens" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {t | t SUBSET {p | prime p /\ &p < z} /\
             &(nproduct t (\p. p)) < z rpow (&5 / &2) * Pw}
        (\t. abs(sum {n:num | n IN B /\ !q. q IN t ==> q divides N n} wt -
                 x / &2 * product t g))
    <= (C3 * Pw) * z rpow (&5 / &2) * sqrt x * log(&2 * &p)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`{p | prime p /\ &p < z}`; `z rpow (&5 / &2) * Pw`]
      PROOT_CARD_PRODUCTS) THEN
    REWRITE_TAC[FINITE_PRIMES_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
      MP_TAC(SPECL [`&1`; `z:real`; `&5 / &2`] RPOW_LE2) THEN
      REWRITE_TAC[RPOW_ONE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `&(CARD {t | t SUBSET {p | prime p /\ &p < z} /\
                  &(nproduct t (\p. p)) < z rpow (&5 / &2) * Pw}) *
      C3 * sqrt x * log(&2 * &p)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `FINITE(t:num->bool) /\ !q. q IN t ==> prime q /\ &q < z`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{p | prime p /\ &p < z}` THEN
        ASM_REWRITE_TAC[FINITE_PRIMES_LT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{n | n IN B /\ !q. q IN t ==> q divides N n} =
        {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
             !q. q IN t
                 ==> q divides p - 1 /\ ?y. (y EXP q == n) (mod p)}`
      SUBST1_TAC THENL
       [EXPAND_TAC "B" THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
        X_GEN_TAC `n:num` THEN REPLICATE_TAC 3 AP_TERM_TAC THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXPAND_TAC ["wt"; "g"] THEN
      USE_THEN "rem" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `(C3 * Pw) * z rpow (&5 / &2) * sqrt x * log(&2 * &p) =
        (z rpow (&5 / &2) * Pw) * C3 * sqrt x * log(&2 * &p)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]];
    ALL_TAC] THEN
  REMOVE_THEN "sieve" (MP_TAC o SPEC `g:num->real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`IMAGE (N:num->num) B`; `\m. sum {n | n IN B /\ (N:num->num) n = m} wt`;
    `x / &2`; `z:real`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; PROOT_IMAGE_SEQUENCE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `m' <= m /\ e <= e' ==> m - e <= s ==> m' - e' <= s`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_LARGE_PRIMES: the primes l >= z. There is C >= 0 such that for a    *)
(* prime p, x >= 1 and z > 0 the sum of PROOT_SIFTED_LOWER is at most the    *)
(* sum of Lambda(n) (1 - n/x) over the primitive roots n <= x plus           *)
(*     omega(p - 1) (x / (2 z) + C sqrt(x) log(2 p)).                        *)
(* An n <= x prime to p of the first sum that is not a primitive root is an  *)
(* l-th power residue for some prime l | p - 1                               *)
(* (PRS_PRIMITIVE_ROOT_CRITERION), and then l >= z. So term by term the      *)
(* first sum is at most the sum over the primitive roots plus the sum over   *)
(* the primes l | p - 1, l >= z, of the sum of the weights of the l-th       *)
(* power residues, which is at most x / (2 l) + |C3| sqrt(x) log(2 p)        *)
(* (PRS_POWER_RESIDUE_SUM for d = l).                                        *)
(* ------------------------------------------------------------------------- *)

let PROOT_LARGE_PRIMES = prove
 (`?C. &0 <= C /\
       !p x z. prime p /\ &1 <= x /\ &0 < z
               ==> sum {n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
                            !l. prime l /\ l divides p - 1 /\ &l < z
                                ==> ~(?y. (y EXP l == n) (mod p))}
                       (\n. mangoldt n * (&1 - &n / x))
                   <= sum {n | 1 <= n /\ &n <= x /\ order p n = p - 1}
                          (\n. mangoldt n * (&1 - &n / x)) +
                      &(CARD {l | prime l /\ l divides p - 1}) *
                      (x / (&2 * z) + C * sqrt x * log(&2 * &p))`,
  X_CHOOSE_THEN `C:real` (LABEL_TAC "P3") PRS_POWER_RESIDUE_SUM THEN
  EXISTS_TAC `abs C` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `x:real`; `z:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] PROOT_WEIGHTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rb = x / (&2 * z) + abs C * sqrt x * log(&2 * &p)` THEN
  SUBGOAL_THEN `&0 <= rb` ASSUME_TAC THENL
   [EXPAND_TAC "rb" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  ABBREV_TAC `ps = {l | prime l /\ l divides p - 1}` THEN
  SUBGOAL_THEN `FINITE(ps:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN MATCH_MP_TAC FINITE_PRIME_DIVISORS THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = {n | 1 <= n /\ &n <= x /\ coprime(n,p)}` THEN
  ABBREV_TAC `wt = \n. mangoldt n * (&1 - &n / x)` THEN
  SUBGOAL_THEN `!n:num. n IN B ==> &0 <= wt n` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "wt"] THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ coprime(n,p) /\
         !l. prime l /\ l divides p - 1 /\ &l < z
             ==> ~(?y. (y EXP l == n) (mod p))} =
    {n | n IN B /\
         !l. prime l /\ l divides p - 1 /\ &l < z
             ==> ~(?y. (y EXP l == n) (mod p))} /\
    {n | 1 <= n /\ &n <= x /\ order p n = p - 1} =
    {n | n IN B /\ order p n = p - 1}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `order p n = p - 1` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n,p)` (fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MP_TAC(SPECL [`p:num`; `n:num`] ORDER_EQ_0) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum B (\n. (if order p n = p - 1 then wt n else &0) +
               sum ps (\l. if z <= &l /\ (?y. (y EXP l == n) (mod p))
                           then wt n else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= wt n /\
      &0 <= sum ps (\l. if z <= &l /\ (?y. (y EXP l == n) (mod p))
                        then wt n else &0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ALL_TAC; COND_CASES_TAC THEN ASM_REAL_ARITH_TAC] THEN
    COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= s ==> a <= &0 + s`) THEN
    MP_TAC(SPECL [`p:num`; `n:num`] PRS_PRIMITIVE_ROOT_CRITERION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n:num) IN B` THEN
      EXPAND_TAC "B" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `l IN ps /\ z <= &l /\ ?y. (y EXP l == n) (mod p)`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "ps" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
        UNDISCH_TAC
         `!l. prime l /\ l divides p - 1 /\ &l < z
              ==> ~(?y. (y EXP l == n) (mod p))` THEN
        REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `l:num` THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{l:num}`; `ps:num->bool`;
      `\l. if z <= &l /\ (?y. (y EXP l == n) (mod p)) then wt n else &0`]
     SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN REWRITE_TAC[REAL_LE_LADD] THEN
  MP_TAC(ISPECL
   [`\n l. if z <= &l /\ (?y. (y EXP l == n) (mod p)) then wt n else &0`;
    `B:num->bool`; `ps:num->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `z <= &l` THEN ASM_REWRITE_TAC[SUM_0] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  REMOVE_THEN "P3" (MP_TAC o SPECL [`p:num`; `l:num`; `x:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(l:num) IN ps` THEN
    EXPAND_TAC "ps" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ coprime(n,p) /\ ?y. (y EXP l == n) (mod p)} =
    {n | n IN B /\ ?y. (y EXP l == n) (mod p)}`
  SUBST1_TAC THENL
   [EXPAND_TAC "B" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `abs(s - a) <= b ==> s <= a + b`)) THEN
  EXPAND_TAC "rb" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `x / (&2 * &l) + C * sqrt x * log(&2 * &p)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_CHOICE: the choice of z. For a, b >= 0 there is B such that for     *)
(* every k >= 1 some z has b <= z, a k log z <= z and                        *)
(* z^5 log(z)^2 <= B k^6: with u = 4 a + b, z = exp(u) k (1 + log k) and     *)
(* B = 7^7 exp(u)^5 (u + 2)^2. Here exp(u) >= 1 + u and                      *)
(* exp(u) >= (u/2)^2 >= a u (EXP_GE_POW), log z = u + log k +                *)
(* log(1 + log k) <= u + 2 log k <= (u + 2) (1 + log k), and                 *)
(* (1 + log k)^7 <= 7^7 exp(log(k) / 7)^7 = 7^7 k.                           *)
(* ------------------------------------------------------------------------- *)

let PROOT_CHOICE = prove
 (`!a b. &0 <= a /\ &0 <= b
         ==> ?B. !k. &1 <= k
                     ==> ?z. b <= z /\ a * k * log z <= z /\
                             z pow 5 * log z pow 2 <= B * k pow 6`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `u = &4 * a + b` THEN
  EXISTS_TAC `&7 pow 7 * exp u pow 5 * (u + &2) pow 2` THEN
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  EXISTS_TAC `exp u * k * (&1 + log k)` THEN
  SUBGOAL_THEN
   `&0 <= log k /\ &1 + u <= exp u /\ a * u <= exp u /\
    (&1 + log k) pow 7 <= &7 pow 7 * k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_EXP_LE_X] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `u:real`] EXP_GE_POW) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= x ==> x <= e ==> a <= e`) THEN
      SUBGOAL_THEN `a * u <= u / &4 * u` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      SUBGOAL_THEN `k = exp(log k / &7) pow 7` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_N] THEN
        REWRITE_TAC[REAL_ARITH `&7 * x / &7 = x`] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(fun th ->
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])] THEN
      REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      MP_TAC(SPEC `log k / &7` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `k:real` LOG_POS) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `t = log k` THEN ABBREV_TAC `E = exp u` THEN
  SUBGOAL_THEN
   `log(E * k * (&1 + t)) = u + t + log(&1 + t) /\
    &0 <= log(&1 + t) /\ log(&1 + t) <= t`
  (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THENL
   [ASM_SIMP_TAC[LOG_LE; LOG_POS; REAL_ARITH `&0 <= t ==> &1 <= &1 + t`] THEN
    SUBGOAL_THEN `&0 < E /\ &0 < k /\ &0 < &1 + t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_LT_MUL] THEN
    MAP_EVERY EXPAND_TAC ["E"; "t"] THEN REWRITE_TAC[LOG_EXP];
    ALL_TAC] THEN
  ABBREV_TAC `l = log(&1 + t)` THEN
  SUBGOAL_THEN `&0 <= u /\ &0 <= E /\ &0 <= k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `E * &1 * &1` THEN
    CONJ_TAC THENL [EXPAND_TAC "u" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ARITH
     `a * k * x <= E * k * y <=> k * a * x <= k * E * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * u <= E /\ a * l <= a * t /\ (&2 * a) * t <= E * t
      ==> a * (u + t + l) <= E * (&1 + t)`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "u" THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(E * k * (&1 + t)) pow 5 * ((u + &2) * (&1 + t)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC(SPECL [`u:real`; `t:real`] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH
       `(E * k * s) pow 5 * (v * s) pow 2 =
        (E pow 5 * v pow 2 * k pow 5) * s pow 7 /\
        (c * e * v) * k pow 6 = (e * v * k pow 5) * c * k`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_POW_2]]]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_THRESHOLD: the inequality of real numbers behind                    *)
(* PROOT_WEIGHTED_POSITIVE. Let c > 0, C2 >= 0, r >= 0, z >= 2, lp >= 1,     *)
(* k = r + 1, (1/c + 2) k log z <= z, z^5 log(z)^2 <= B k^6, Z > 0 with      *)
(* Z^2 = z^5, D = 2 (C1 + C2) / c and x >= (D^2 |B| + 1) k^6 lp^2. If s is   *)
(* at least                                                                  *)
(*     c x / log z - C1 Z sqrt(x) lp - r (x / (2 z) + C2 sqrt(x) lp)         *)
(* (when x >= 1), then s > 0. Indeed log z >= log 2 >= 1/2, so               *)
(* k log z <= c z and k <= z <= Z; x >= 1; and                               *)
(* (D Z log z lp)^2 = D^2 z^5 log(z)^2 lp^2 <= D^2 B k^6 lp^2 < x, so        *)
(* D Z log z lp < sqrt(x). With U = c / (2 log z): r x / (2 z) <= U x and    *)
(* r C2 sqrt(x) lp <= Z C2 sqrt(x) lp, so s >= U x - (C1 + C2) Z lp sqrt(x), *)
(* and (C1 + C2) Z lp = U D Z log z lp < U sqrt(x).                          *)
(* ------------------------------------------------------------------------- *)

let PROOT_THRESHOLD = prove
 (`!c C1 C2 B r z Z lp x s.
        &0 < c /\ &0 <= C2 /\ &0 <= r /\ &2 <= z /\ &1 <= lp /\
        (inv c + &2) * (r + &1) * log z <= z /\
        z pow 5 * log z pow 2 <= B * (r + &1) pow 6 /\
        &0 < Z /\ Z pow 2 = z pow 5 /\
        ((&2 * (C1 + C2) / c) pow 2 * abs B + &1) * (r + &1) pow 6 *
        lp pow 2 <= x /\
        (&1 <= x
         ==> c * x / log z - C1 * Z * sqrt x * lp -
             r * (x / (&2 * z) + C2 * sqrt x * lp) <= s)
        ==> &0 < s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = r + &1` THEN ABBREV_TAC `lz = log z` THEN
  ABBREV_TAC `D = &2 * (C1 + C2) / c` THEN
  SUBGOAL_THEN `&1 <= k /\ &1 / &2 <= lz /\ &0 < z` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "lz"] THEN
    MP_TAC(SPECL [`&2`; `z:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC LOG_2_LOWER THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k * lz /\ &0 <= inv c * k * lz /\
                &0 <= k * (lz - &1 / &2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `k * lz <= c * z /\ k <= z` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN REWRITE_TAC[real_div] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `z <= Z` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= k pow 6 * lp pow 2` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE_1; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= x` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= (D pow 2 * abs B) * k pow 6 * lp pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_POW_2; REAL_ABS_POS];
        ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sx = sqrt x` THEN
  SUBGOAL_THEN `&0 < sx /\ sx pow 2 = x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `D * Z * lz * lp < sx` ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN MATCH_MP_TAC REAL_LT_RSQRT THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `D pow 2 * (B * k pow 6) * lp pow 2` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `(D pow 2 * abs B + &1) * k pow 6 * lp pow 2` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(D pow 2 * B) * (k pow 6 * lp pow 2) <=
        (D pow 2 * abs B) * (k pow 6 * lp pow 2)`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
          REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        UNDISCH_TAC `&1 <= k pow 6 * lp pow 2` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `U = c / (&2 * lz)` THEN
  SUBGOAL_THEN `&0 < lz /\ &0 < &2 * z /\ &0 < &2 * lz` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * (x / (&2 * z) + C2 * sx * lp) <= U * x + Z * C2 * sx * lp`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `r * x / (&2 * z) = r / (&2 * z) * x` SUBST1_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      EXPAND_TAC "U" THEN ASM_SIMP_TAC[RAT_LEMMA4] THEN
      SUBGOAL_THEN `r * lz <= k * lz` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((C1 + C2) * Z * lp) * sx < U * x` ASSUME_TAC THENL
   [SUBGOAL_THEN `(C1 + C2) * Z * lp = U * D * Z * lz * lp` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["U"; "D"] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < c`; `&0 < lz`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `x = sx * sx` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_POW_2]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * sx < (U * sx) * sx ==> a * sx < U * sx * sx`) THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * x / lz = &2 * U * x` SUBST1_TAC THENL
   [EXPAND_TAC "U" THEN UNDISCH_TAC `&0 < lz` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PROOT_WEIGHTED_POSITIVE: there is C such that for a prime p and           *)
(* x >= C (omega(p - 1) + 1)^6 log(2 p)^2 the sum of Lambda(n) (1 - n/x)     *)
(* over the primitive roots n <= x modulo p is positive. With w, c, C1 of    *)
(* PROOT_SIFTED_LOWER, C2 of PROOT_LARGE_PRIMES and B of PROOT_CHOICE for    *)
(* a = 1/c + 2 and b = w, C = (2 (C1 + C2) / c)^2 |B| + 1 serves: take the   *)
(* z of PROOT_CHOICE for k = omega(p - 1) + 1 and apply PROOT_THRESHOLD      *)
(* with Z = z^(5/2) and lp = log(2 p) >= log 4 >= 1.                         *)
(* ------------------------------------------------------------------------- *)

let PROOT_WEIGHTED_POSITIVE = prove
 (`?C. !p x. prime p /\
             C * (&(CARD {l | prime l /\ l divides p - 1}) + &1) pow 6 *
             log(&2 * &p) pow 2 <= x
             ==> &0 < sum {n | 1 <= n /\ &n <= x /\ order p n = p - 1}
                          (\n. mangoldt n * (&1 - &n / x))`,
  X_CHOOSE_THEN `w:real` (X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `C1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "sift"))))) PROOT_SIFTED_LOWER THEN
  X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "large"))
    PROOT_LARGE_PRIMES THEN
  MP_TAC(SPECL [`inv c + &2`; `w:real`] PROOT_CHOICE) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &2`) THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "choice"))] THEN
  EXISTS_TAC `(&2 * (C1 + C2) / c) pow 2 * abs B + &1` THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `x:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `r = &(CARD {l | prime l /\ l divides p - 1})` THEN
  REMOVE_THEN "choice" (MP_TAC o SPEC `r + &1`) THEN ANTS_TAC THENL
   [EXPAND_TAC "r" THEN
    REWRITE_TAC[REAL_ARITH `&1 <= r + &1 <=> &0 <= r`; REAL_POS];
    DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC(SPECL
   [`c:real`; `C1:real`; `C2:real`; `B:real`; `r:real`; `z:real`;
    `z rpow (&5 / &2)`; `log(&2 * &p)`; `x:real`] PROOT_THRESHOLD) THEN
  SUBGOAL_THEN `&0 < z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_POS_LT] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_POS];
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log(&4)` THEN CONJ_TAC THENL
     [SUBST1_TAC(REAL_ARITH `&4 = &2 pow 2`) THEN
      SIMP_TAC[LOG_POW; REAL_ARITH `&0 < &2`] THEN MP_TAC LOG_2_LOWER THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_TAC THEN
    REMOVE_THEN "sift" (MP_TAC o SPECL [`p:num`; `x:real`; `z:real`]) THEN
    REMOVE_THEN "large" (MP_TAC o SPECL [`p:num`; `x:real`; `z:real`]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* PROOT_PRIME_POWER: if q^k, k >= 1, is a primitive root modulo the prime   *)
(* p, so is q. For q is prime to p (ORDER_EQ_0), its order divides           *)
(* phi(p) = p - 1 (ORDER_DIVIDES_PHI), and the order p - 1 of q^k is the     *)
(* order of q divided by a number (ORDER_EXP_GEN).                           *)
(* ------------------------------------------------------------------------- *)

let PROOT_PRIME_POWER = prove
 (`!p q k. prime p /\ ~(k = 0) /\ order p (q EXP k) = p - 1
           ==> order p q = p - 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `coprime(p,q)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `q EXP k`] ORDER_EQ_0) THEN
    ASM_SIMP_TAC[COPRIME_REXP; ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `p:num`] ORDER_DIVIDES_PHI) THEN
  ASM_SIMP_TAC[PHI_PRIME] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[ORDER_EXP_GEN] THEN
  MP_TAC(SPECL [`order p q`; `gcd(order p q,k)`] DIV_LE) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* LEAST_PRIMITIVE_ROOT_OMEGA: with C the constant of                        *)
(* PROOT_WEIGHTED_POSITIVE, 4 |C| serves. For                                *)
(* x = |C| (omega(p - 1) + 1)^6 log(2 p)^2 the sum of Lambda(n) (1 - n/x)    *)
(* over the primitive roots n <= x is positive, so some term is not 0        *)
(* (SUM_EQ_0): Lambda(n) is not 0, so n = q^j with q prime and j >= 1        *)
(* (mangoldt), q is a primitive root (PROOT_PRIME_POWER), and                *)
(* q <= n <= x <= 4 |C| (omega(p - 1) + 1)^6 log(p)^2, as                    *)
(* log(2 p) = log 2 + log p <= 2 log p.                                      *)
(* ------------------------------------------------------------------------- *)

let LEAST_PRIMITIVE_ROOT_OMEGA = prove
 (`?C. !p. prime p
           ==> ?g. prime g /\
                   &g <= C *
                         (&(CARD {l | prime l /\ l divides p - 1}) + &1)
                         pow 6 *
                         log(&p) pow 2 /\
                   order p g = p - 1`,
  X_CHOOSE_TAC `C:real` PROOT_WEIGHTED_POSITIVE THEN
  EXISTS_TAC `&4 * abs C` THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  ABBREV_TAC `k = &(CARD {l | prime l /\ l divides p - 1}) + &1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`p:num`; `abs C * k pow 6 * log(&2 * &p) pow 2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN EXPAND_TAC "k" THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_POS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `&0 < x ==> ~(x = &0)`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[GSYM CONTRAPOS_THM]
    SUM_EQ_0)) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_ELIM_THM; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(mangoldt n = &0)` THEN REWRITE_TAC[mangoldt] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PROOT_PRIME_POWER THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[]]] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`q:num`; `1`; `j:num`] LE_EXP) THEN
    ASM_SIMP_TAC[EXP_1; PRIME_IMP_NZ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `n <= x ==> x <= y ==> n <= y`)) THEN
  REWRITE_TAC[REAL_ARITH
   `a * k * l <= (&4 * a) * k * m <=> (a * k) * l <= (a * k) * &4 * m`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN EXPAND_TAC "k" THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&4 * x pow 2 = (&2 * x) pow 2`] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  SUBGOAL_THEN
   `log(&2 * &p) = log(&2) + log(&p) /\ log(&2) <= log(&p) /\ &0 < log(&2)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* LEAST_PRIME_PRIMITIVE_ROOT: omega(p - 1) <= log(p - 1) / log 2            *)
(* (OMEGA_LE_LOG) and 1 <= log(p) / log 2, so                                *)
(* omega(p - 1) + 1 <= (2 / log 2) log p, and with C the constant of         *)
(* LEAST_PRIMITIVE_ROOT_OMEGA, |C| (2 / log 2)^6 serves.                     *)
(* ------------------------------------------------------------------------- *)

let LEAST_PRIME_PRIMITIVE_ROOT = prove
 (`?C. !p. prime p
           ==> ?g. prime g /\ &g <= C * log(&p) pow 8 /\ order p g = p - 1`,
  X_CHOOSE_TAC `C:real` LEAST_PRIMITIVE_ROOT_OMEGA THEN
  EXISTS_TAC `abs C * (&2 / log(&2)) pow 6` THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `g <= x ==> x <= y ==> g <= y`)) THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  ABBREV_TAC `k = &(CARD {l | prime l /\ l divides p - 1}) + &1` THEN
  SUBGOAL_THEN `&0 < log(&2) /\ log(&2) <= log(&p)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= k /\ k <= &2 / log(&2) * log(&p)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[REAL_OF_NUM_ADD; REAL_POS] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    SUBGOAL_THEN
     `&(CARD {l | prime l /\ l divides p - 1}) <= log(&(p - 1)) / log(&2) /\
      log(&(p - 1)) / log(&2) <= log(&p) / log(&2) /\
      &1 <= log(&p) / log(&2)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
        MATCH_MP_TAC OMEGA_LE_LOG THEN ASM_ARITH_TAC;
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH `&2 / a * b = b / a + b / a`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * (&2 / log(&2) * log(&p)) pow 6 * log(&p) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C * k pow 6 * log(&p) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* LEAST_PRIMITIVE_ROOT: the remainder g MOD p of the prime primitive root   *)
(* g of LEAST_PRIME_PRIMITIVE_ROOT has the order of g (ORDER_MOD), is below  *)
(* p and at most g, and is not 0, as 0 is not prime to p.                    *)
(* ------------------------------------------------------------------------- *)

let LEAST_PRIMITIVE_ROOT = prove
 (`?C. !p. prime p
           ==> ?g. 0 < g /\ g < p /\ &g <= C * log(&p) pow 8 /\
                   order p g = p - 1`,
  X_CHOOSE_TAC `C:real` LEAST_PRIME_PRIMITIVE_ROOT THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g MOD p` THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ORDER_MOD] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `g MOD p`] ORDER_EQ_0) THEN
    REWRITE_TAC[ORDER_MOD] THEN ASM_REWRITE_TAC[COPRIME_0] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `2 <= p ==> ~(p = 0)`];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `g <= x ==> m <= g ==> m <= x`)) THEN
    REWRITE_TAC[REAL_OF_NUM_LE; MOD_LE]]);;

prioritize_real();;
prioritize_num();;
