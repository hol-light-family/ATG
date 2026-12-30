(* ========================================================================= *)
(* The theorem of Frobenius on the Frobenius elements of the prime ideals,   *)
(* with the error term of the extended Riemann hypothesis: for a Galois      *)
(* extension l / k of number fields with the group G and an element a of G,  *)
(* the number of the unramified prime ideals of k of norm at most x whose    *)
(* Frobenius elements generate conjugates of the cyclic group <a>.           *)
(*                                                                           *)
(*   FROBENIUS_DENSITY_ERH                                                   *)
(*     |- ?C. !(h:A->B) k l a x.                                             *)
(*            number_field l /\ galois_extension(k,l) h /\                   *)
(*            a IN group_carrier(galois_group(k,l) h) /\ &2 <= x             *)
(*            ==> abs(&(CARD                                                 *)
(*                       {p | prime_ideal (ring_of_integers k) p /\          *)
(*                            ~(p = {ring_0 k}) /\                           *)
(*                            &(ideal_norm (ring_of_integers k) p) <= x /\   *)
(*                            unramified                                     *)
(*                             (ring_of_integers k,ring_of_integers l)       *)
(*                             h p /\                                        *)
(*                            ?Q g. prime_ideal (ring_of_integers l) Q /\    *)
(*                                  IMAGE h p SUBSET Q /\                    *)
(*                                  g IN group_carrier                       *)
(*                                        (galois_group(k,l) h) /\           *)
(*                                  group_carrier                            *)
(*                                   (subgroup_generated                     *)
(*                                     (galois_group(k,l) h)                 *)
(*                                     {frobenius_element (k,l) h            *)
(*                                       (ring_of_integers l) Q}) =          *)
(*                                  IMAGE                                    *)
(*                                   (group_conjugation                      *)
(*                                     (galois_group(k,l) h) g)              *)
(*                                   (group_carrier                          *)
(*                                     (subgroup_generated                   *)
(*                                       (galois_group(k,l) h) {a}))}) -     *)
(*                    &(CARD                                                 *)
(*                       {t | t IN group_carrier(galois_group(k,l) h) /\     *)
(*                            ?g. g IN group_carrier                         *)
(*                                      (galois_group(k,l) h) /\             *)
(*                                group_carrier                              *)
(*                                 (subgroup_generated                       *)
(*                                   (galois_group(k,l) h) {t}) =            *)
(*                                IMAGE                                      *)
(*                                 (group_conjugation                        *)
(*                                   (galois_group(k,l) h) g)                *)
(*                                 (group_carrier                            *)
(*                                   (subgroup_generated                     *)
(*                                     (galois_group(k,l) h) {a}))}) /       *)
(*                    &(CARD(group_carrier(galois_group(k,l) h))) *          *)
(*                    real_integral (real_interval[&2,x]) (\t. inv(log t)))  *)
(*                <= C * sqrt x *                                            *)
(*                   log(abs(real_of_int(number_field_discriminant l)) *     *)
(*                       x pow (extension_degree                             *)
(*                               (subfield_generated l {},l) I))             *)
(*                                                                           *)
(*   FROBENIUS_DENSITY_ERH_FIELD                                             *)
(*     |- !(h:A->B) k l a.                                                   *)
(*            number_field l /\ galois_extension(k,l) h /\                   *)
(*            a IN group_carrier(galois_group(k,l) h)                        *)
(*            ==> ?C. !x.                                                    *)
(*                  &2 <= x                                                  *)
(*                  ==> abs(&(CARD                                           *)
(*                             {p | prime_ideal (ring_of_integers k) p /\    *)
(*                                  ~(p = {ring_0 k}) /\                     *)
(*                                  &(ideal_norm (ring_of_integers k) p)     *)
(*                                  <= x /\                                  *)
(*                                  unramified                               *)
(*                                   (ring_of_integers k,ring_of_integers l) *)
(*                                   h p /\                                  *)
(*                                  ?Q g. prime_ideal                        *)
(*                                         (ring_of_integers l) Q /\         *)
(*                                        IMAGE h p SUBSET Q /\              *)
(*                                        g IN group_carrier                 *)
(*                                              (galois_group(k,l) h) /\     *)
(*                                        group_carrier                      *)
(*                                         (subgroup_generated               *)
(*                                           (galois_group(k,l) h)           *)
(*                                           {frobenius_element (k,l) h      *)
(*                                             (ring_of_integers l) Q}) =    *)
(*                                        IMAGE                              *)
(*                                         (group_conjugation                *)
(*                                           (galois_group(k,l) h) g)        *)
(*                                         (group_carrier                    *)
(*                                           (subgroup_generated             *)
(*                                             (galois_group(k,l) h)         *)
(*                                             {a}))}) -                     *)
(*                          &(CARD                                           *)
(*                             {t | t IN group_carrier                       *)
(*                                        (galois_group(k,l) h) /\           *)
(*                                  ?g. g IN group_carrier                   *)
(*                                            (galois_group(k,l) h) /\       *)
(*                                      group_carrier                        *)
(*                                       (subgroup_generated                 *)
(*                                         (galois_group(k,l) h) {t}) =      *)
(*                                      IMAGE                                *)
(*                                       (group_conjugation                  *)
(*                                         (galois_group(k,l) h) g)          *)
(*                                       (group_carrier                      *)
(*                                         (subgroup_generated               *)
(*                                           (galois_group(k,l) h)           *)
(*                                           {a}))}) /                       *)
(*                          &(CARD(group_carrier(galois_group(k,l) h))) *    *)
(*                          real_integral (real_interval[&2,x])              *)
(*                                        (\t. inv(log t)))                  *)
(*                      <= C * sqrt x * log x                                *)
(*                                                                           *)
(* In the usual notation: l is a number field of degree [l:Q] with the       *)
(* discriminant d_l, d = |d_l|; k is a field with an embedding h into l over *)
(* which l is Galois, with the group G (then k is a number field); N p is    *)
(* the norm of an ideal p of the ring of integers of k. A nonzero prime      *)
(* ideal p of k is unramified in l if every prime ideal Q of l above p has   *)
(* the ramification index 1; each such Q has a Frobenius element Frob_Q in   *)
(* G, and the Frobenius elements at the prime ideals above p are the         *)
(* conjugates of one of them. For a in G let                                 *)
(*                                                                           *)
(*   pi_a(x) = the number of the nonzero prime ideals p of k with N p <= x,  *)
(*             unramified in l, such that <Frob_Q> = g <a> g^-1 for some     *)
(*             prime ideal Q of l above p and some g in G,                   *)
(*   D_a     = the number of the t in G such that <t> is a conjugate of <a>  *)
(*             (these t form the division of a).                             *)
(*                                                                           *)
(* Then, for x >= 2,                                                         *)
(*                                                                           *)
(*   | pi_a(x) - (D_a / #G) Li(x) | <= C sqrt(x) log(d x^[l:Q])              *)
(*                                                                           *)
(* with one constant C for all l, k, h and a; and for one extension the      *)
(* right side can be written C sqrt(x) log x, with a constant that depends   *)
(* on the extension. For the trivial extension (l = k) this is the prime     *)
(* ideal theorem PRIME_IDEAL_THEOREM of Extras/prime_ideal_theorem.ml; for   *)
(* a = 1 the p in question are the nonzero prime ideals of norm at most x    *)
(* that split completely in l, and the density is 1 / [l:k].                 *)
(*                                                                           *)
(* The density D_a / #G is that of the density theorem of Frobenius (G.      *)
(* Frobenius, "Ueber Beziehungen zwischen den Primidealen eines              *)
(* algebraischen Koerpers und den Substitutionen seiner Gruppe",             *)
(* Sitzungsberichte der Koeniglich Preussischen Akademie der Wissenschaften  *)
(* zu Berlin, 1896; J. Neukirch, Algebraic Number Theory, VII.13.4), which   *)
(* HOL Light proves for the Dirichlet density                                *)
(* (NUMBER_FIELD_FROBENIUS_DENSITY of ANT/frobenius_density.ml); the set of  *)
(* the prime ideals and the density are written here as there, with the      *)
(* clause on the norm added. The error term is what the extended Riemann     *)
(* hypothesis for the Dedekind zeta functions of the fields between k and l  *)
(* gives; the hypothesis is a theorem of this repository                     *)
(* (ERH_GRH_DEDEKIND_ZETA_ZEROS of RH/grh_strong_erh.ml), so the statements  *)
(* have no hypothesis. For the conjugacy class of an element in the place of *)
(* its division, the estimate with this error term is the effective form of  *)
(* Chebotarev's density theorem under the hypothesis, due to J. C. Lagarias  *)
(* and A. M. Odlyzko ("Effective versions of the Chebotarev density          *)
(* theorem", in Algebraic number fields, ed. A. Froehlich, Academic Press,   *)
(* 1977), with the error term as J.-P. Serre writes it ("Quelques            *)
(* applications du theoreme de densite de Chebotarev", Publ. Math. IHES,     *)
(* 1981). A division is a union of conjugacy classes, so that theorem        *)
(* implies the one here; it is not proved here. What is proved needs no      *)
(* L-functions other than the Dedekind zeta functions: as in the proof of    *)
(* Frobenius's theorem, the prime ideal theorem for the fixed fields of the  *)
(* subgroups of <a> is enough. In the statements:                            *)
(*                                                                           *)
(* - number_field l (ANT/numfield.ml of HOL Light) says that the ring l,     *)
(*   with elements of the type B, is a field of characteristic 0 of finite   *)
(*   degree over its prime subfield subfield_generated l {}, a copy of Q;    *)
(*   extension_degree (subfield_generated l {},l) I is the degree [l:Q],     *)
(*   ring_of_integers l the ring of integers, and                            *)
(*   number_field_discriminant l (ANT/discriminant.ml) the discriminant d_l, *)
(*   an integer that is not 0, so that abs(real_of_int ...) is d >= 1.       *)
(* - galois_extension(k,l) h (Library/galois.ml) says that h is an embedding *)
(*   of the field k, with elements of the type A, into l, and that l is a    *)
(*   Galois extension of the image of k. galois_group(k,l) h is the group G  *)
(*   of the automorphisms of l that fix the image of k, and group_carrier    *)
(*   gives its set of elements. C is one constant for all number fields l    *)
(*   with elements of the type B and all such k, h and a in G.               *)
(* - prime_ideal (ring_of_integers k) p says that p is a prime ideal of the  *)
(*   ring of integers of k, {ring_0 k} is its zero ideal, and ideal_norm     *)
(*   (ring_of_integers k) p (ANT/ideal_norm.ml) is the norm N p. The clause  *)
(*   ~(p = {ring_0 k}) is not idle: the norm of the zero ideal is the        *)
(*   cardinality of an infinite set, which HOL Light leaves undetermined.    *)
(* - IMAGE h p SUBSET Q says that the prime ideal Q of the ring of integers  *)
(*   of l lies above p. unramified (ring_of_integers k,ring_of_integers l)   *)
(*   h p (ANT/splitting_types.ml) says that every prime ideal Q above p has  *)
(*   the ramification index 1 and a separable residue field extension.       *)
(* - frobenius_element (k,l) h (ring_of_integers l) Q (ANT/decomposition.ml) *)
(*   is the Frobenius element at Q: the element f of G with f(x) = x^(N p)   *)
(*   modulo Q for all integers x of l (NUMBER_FIELD_FROBENIUS_ELEMENT of     *)
(*   ANT/nf_decomposition.ml).                                               *)
(* - subgroup_generated G {t} (Library/grouptheory.ml) is the cyclic         *)
(*   subgroup <t>, and group_conjugation G g is the map x -> g x g^-1, so    *)
(*   that IMAGE (group_conjugation G g) (group_carrier(subgroup_generated G  *)
(*   {a})) is g <a> g^-1.                                                    *)
(* - real_integral (real_interval[&2,x]) (\t. inv(log t)) is Li(x), the      *)
(*   integral of 1 / log t from 2 to x (Multivariate/realanalysis.ml); log   *)
(*   is the natural logarithm and & embeds the natural numbers in the real   *)
(*   numbers.                                                                *)
(*                                                                           *)
(* The route is that of the proof of the density theorem in                  *)
(* ANT/frobenius_density.ml, with the numbers of the prime ideals of norm at *)
(* most x in the place of Dirichlet series, the prime ideal theorem with its *)
(* error term in the place of the pole of the Dedekind zeta function, and    *)
(* Moebius inversion in the place of an induction over the divisors.         *)
(*                                                                           *)
(* - The fixed fields. Let H be a subgroup of G and M its fixed field. Then  *)
(*   k lies in M by h, M is a number field, [l:M] = #H and [M:k] #H = [l:k]  *)
(*   (FROB_FIXED_FIELD_BASE, from GALOIS_GROUP_FIXED_FIELD,                  *)
(*   GALOIS_CORRESPONDENCE_DEGREE and GALOIS_EXTENSION_EQ_CARD of            *)
(*   Library/galois.ml and NUMBER_FIELD_INTERMEDIATE_FIELD of                *)
(*   ANT/decomposition_field.ml). So #H [M:Q] = [l:Q] by the tower law, and  *)
(*   #H log d_M <= log d_l, as d_M^[l:M] divides d_l and d_l is not 0        *)
(*   (FROB_FIXED_FIELD, with NUMBER_FIELD_DISCRIMINANT_POW_DIVIDES of        *)
(*   ANT/discriminant_extension.ml).                                         *)
(* - The finite identity for a subgroup. Let fr(p) be the Frobenius element  *)
(*   at some prime ideal of l above p, for every unramified p. The prime     *)
(*   ideals of M of norm m, for a prime number m, lie above the prime ideals *)
(*   p of k of norm m and have the residue degree one over p                 *)
(*   (NUMBER_FIELD_PRIME_NORM_CARD of ANT/relative_split.ml), and above an   *)
(*   unramified p there are #{g in G : g fr(p) g^-1 in H} / #H of them       *)
(*   (NUMBER_FIELD_FIXED_FIELD_DEGREE_ONE_CARD of ANT/frobenius_density.ml). *)
(*   So #H times the number of the prime ideals of M of norm m is the sum of *)
(*   #{g : g fr(p) g^-1 in H} over the unramified p of norm m, plus #H times *)
(*   the number of the prime ideals of M of residue degree one above the p   *)
(*   of norm m that are not unramified (FROB_SUBGROUP_IDENTITY).             *)
(* - The ramified primes. Above each p there are at most [M:k] prime ideals  *)
(*   of M (NUMBER_FIELD_CARD_PRIME_IDEALS_ABOVE of ANT/relative_degree.ml),  *)
(*   and [l:k] times the number of the p of norm m that are not unramified   *)
(*   in l is at most 2 v_m(d_l), for the exponent v_m(d_l) of m in the       *)
(*   discriminant (RMP_GALOIS_RAMIFIED_CARD of Extras/ramified_primes.ml).   *)
(*   So the last term of the identity is at most 2 v_m(d_l)                  *)
(*   (FROB_SUBGROUP_NORM_PRIME), and its sum over the primes m <= x is at    *)
(*   most 4 log d_l (LPI_DISCRIMINANT_INDEX_SUM of                           *)
(*   Extras/least_prime_ideal.ml): the error term needs no term for the      *)
(*   primes that divide the discriminant.                                    *)
(* - The sum for a subgroup (FROB_SUBGROUP_COUNT). The sum F(H) of           *)
(*   #{g : g fr(p) g^-1 in H} over the unramified p of prime norm at most x, *)
(*   taken norm by norm (FROB_NSUM_NORM_PRIME), is therefore #H times the    *)
(*   number of the prime ideals of M of prime norm at most x, up to          *)
(*   4 log d_l. That number differs from the number of all prime ideals of M *)
(*   of norm at most x by at most 72 [M:Q] sqrt(x) (LPI_NORM_PRIME_COUNT of  *)
(*   Extras/least_prime_ideal.ml), and the latter is Li(x) up to             *)
(*   C0 sqrt(x) log(d_M x^[M:Q]) by PRIME_IDEAL_THEOREM for M, a number      *)
(*   field with elements of the type B. With #H [M:Q] = [l:Q] and            *)
(*   #H log d_M <= log d_l:                                                  *)
(*     | F(H) - #H Li(x) | <= (|C0| + 148) sqrt(x) log(d x^[l:Q]),           *)
(*   the same bound E for every subgroup H.                                  *)
(* - Moebius inversion with errors (FROB_MOBIUS). If the divisor sums D(d)   *)
(*   of a function v are at most E in absolute value at the divisors d of n, *)
(*   then |v(n)| <= n E: by MOBIUS_INVERSION of Library/multiplicative.ml    *)
(*   v(n) is a sum of at most n terms mobius(d) D(n/d). (An induction over   *)
(*   the divisors would lose a factor that grows with the number of the      *)
(*   ordered factorizations of n.)                                           *)
(* - The group theory (FROB_COUNT_CYCLIC). Let n be the order of a. For d    *)
(*   dividing n the y in <a> with y^d = 1 form a subgroup H_d. With w(e) the *)
(*   number of the pairs (p,g) such that g fr(p) g^-1 is an element of order *)
(*   e of <a>, and c(e) the number of the elements of order e of <a>, F(H_d) *)
(*   is the sum of w(e) and #H_d the sum of c(e) over the divisors e of d    *)
(*   (CARD_CONJUGATES_IN_TORSION_NSUM and CARD_RESTRICT_POW_EQ_ID of         *)
(*   Library/grouptheory.ml). So the divisor sums of w(e) - c(e) Li(x) are   *)
(*   at most E in absolute value, and |w(n) - c(n) Li(x)| <= n E. Now w(n)   *)
(*   is #N times the number of the p with <fr(p)> conjugate to <a>, for the  *)
(*   normalizer N of <a> (CARD_CONJUGATES_INTO_CYCLIC_GENERATORS), c(n) / #N *)
(*   is D_a / #G (CARD_CYCLIC_SUBGROUP_DIVISION), and n <= #N as <a> lies in *)
(*   N: the number of these p is (D_a / #G) Li(x) up to E, with no loss in   *)
(*   the constant.                                                           *)
(* - The theorem. Choose fr(p) with <fr(p)> conjugate to <a> whenever some   *)
(*   prime ideal above p has that (FROB_FROBENIUS_CHOICE); then the p just   *)
(*   counted are the p of prime norm of the theorem. The others have a norm  *)
(*   at most x that is not a prime, and are at most 72 [k:Q] sqrt(x) in      *)
(*   number (FROB_NONPRIME_NORM_CARD, from LPI_NORM_PRIME_COUNT), where      *)
(*   [k:Q] <= [l:Q] <= 2 log(d x^[l:Q]) (FROB_BASE_FIELD). For one extension *)
(*   log(d x^[l:Q]) <= (log d / log 2 + [l:Q]) log x for x >= 2, and         *)
(*   PIT_FIELD_BOUND of Extras/prime_ideal_theorem.ml turns the bound into   *)
(*   one of the form C sqrt(x) log x.                                        *)
(*                                                                           *)
(* The small lemmas: FROB_FINITE_PRIME_IDEALS (finitely many nonzero prime   *)
(* ideals have a norm at most x, or a given norm), FROB_NSUM_NORM_PRIME (a   *)
(* sum over the prime ideals of prime norm at most x with a given property,  *)
(* taken norm by norm). The lemmas up to FROB_FROBENIUS_CHOICE are proved    *)
(* from HOL Light alone; the theorems of Extras/ enter in the five theorems  *)
(* after it.                                                                 *)
(*                                                                           *)
(* Needs: Extras/ramified_primes.ml (RMP_GALOIS_RAMIFIED_CARD),              *)
(* Extras/least_prime_ideal.ml (LPI_NORM_PRIME_COUNT,                        *)
(* LPI_DISCRIMINANT_INDEX_SUM) and Extras/prime_ideal_theorem.ml             *)
(* (PRIME_IDEAL_THEOREM, PIT_LOG_DISCRIMINANT, PIT_FIELD_BOUND), whose load  *)
(* reads the proof of the extended Riemann hypothesis and the files of von   *)
(* Koch's theorem. Of HOL Light: ANT/frobenius_density.ml                    *)
(* (NUMBER_FIELD_FIXED_FIELD_DEGREE_ONE_CARD), ANT/discriminant_extension.ml *)
(* (NUMBER_FIELD_DISCRIMINANT_POW_DIVIDES), ANT/decomposition_field.ml       *)
(* (NUMBER_FIELD_INTERMEDIATE_FIELD), ANT/nf_decomposition.ml                *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT), ANT/decomposition.ml                    *)
(* (DECOMPOSITION_GROUP), ANT/splitting_types.ml (unramified,                *)
(* weakly_unramified, UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED),                     *)
(* ANT/relative_split.ml (NUMBER_FIELD_TOWER_LAW,                            *)
(* NUMBER_FIELD_HOMOMORPHIC_PREIMAGE, NUMBER_FIELD_PRIME_NORM_CARD,          *)
(* NUMBER_FIELD_PRIME_IDEALS_ABOVE), ANT/relative_degree.ml                  *)
(* (NUMBER_FIELD_CARD_PRIME_IDEALS_ABOVE), ANT/classgroup.ml                 *)
(* (NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM), ANT/discriminant.ml      *)
(* (NUMBER_FIELD_DISCRIMINANT_NONZERO), ANT/numfield.ml                      *)
(* (NUMBER_FIELD_IMP_FIELD, NUMBER_FIELD_DEGREE_POS), Library/galois.ml      *)
(* (FINITE_GALOIS_GROUP, GALOIS_IMP_FIELD_EXTENSION,                         *)
(* GALOIS_GROUP_FIXED_FIELD, GALOIS_CORRESPONDENCE_DEGREE,                   *)
(* GALOIS_EXTENSION_EQ_CARD),                                                *)
(* Library/grouptheory.ml (the four theorems named above,                    *)
(* CYCLIC_SUBGROUP_TORSION_SUBGROUP, CARD_CYCLIC_SUBGROUP_ORDER,             *)
(* GROUP_NORMALIZER_SUBSET, FINITE_GROUP_NORMALIZER,                         *)
(* FINITE_GROUP_ELEMENT_ORDER_NONZERO, SUBGROUP_SUBGROUP_GENERATED,          *)
(* GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET, GROUP_CARRIER_NONEMPTY),         *)
(* Library/multiplicative.ml (mobius, MOBIUS_INVERSION), Library/prime.ml    *)
(* (FINITE_DIVISORS, DIVIDES_REFL, DIVIDES_ZERO), Library/integer.ml         *)
(* (INT_DIVIDES_LE), Library/fieldtheory.ml (field_extension),               *)
(* Library/ringtheory.ml (RING_MONOMORPHISM_IMP_HOMOMORPHISM),               *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL), Examples/mangoldt.ml             *)
(* (LOG_2_BOUNDS), Multivariate/realanalysis.ml (real_integral) and          *)
(* Multivariate/transcendentals.ml (LOG_POW, LOG_MONO_LE_IMP), with the      *)
(* files below them.                                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/ramified_primes.ml";;
type_invention_error := false;;
needs "Extras/least_prime_ideal.ml";;
type_invention_error := false;;
needs "Extras/prime_ideal_theorem.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/galois.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Examples/mangoldt.ml";;
needs "Sieve/primes.ml";;
needs "ANT/numfield.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/discriminant_extension.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Moebius inversion with errors. If the divisor sums D(d) of a function v   *)
(* are at most E in absolute value at the divisors d of m, then              *)
(* |v(m)| <= m E: by MOBIUS_INVERSION v(m) is the sum of mobius(d) D(m/d)    *)
(* over the divisors d of m, of which there are at most m, and               *)
(* |mobius(d)| <= 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let FROB_MOBIUS = prove
 (`!v D m E.
        1 <= m /\ (!n. 1 <= n ==> D n = sum {e | e divides n} v) /\
        (!d. d divides m ==> abs(D d) <= E)
        ==> abs(v m) <= &m * E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`v:num->real`; `D:num->real`] MOBIUS_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {d | d divides m}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum {d | d divides m} (\d. E)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[mobius] THEN COND_CASES_TAC THEN
      REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_ONE;
                  REAL_LE_REFL; REAL_POS];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      CONV_TAC NUMBER_RULE];
    ASM_SIMP_TAC[SUM_CONST] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `CARD(1..m)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]] THEN
    MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_CASES_TAC `d = 0` THENL
     [UNDISCH_TAC `d divides m` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The group theory. G is a finite group, a an element of G of order n and   *)
(* C = <a>; fr(p) is an element of G for each p of a finite set S, L and E   *)
(* are real numbers. Suppose that for every subgroup H of G inside C the     *)
(* number F(H) of the pairs (p,g) with g fr(p) g^-1 in H differs from #H L   *)
(* by at most E. Then the number of the p in S with <fr(p)> conjugate to C   *)
(* differs from (#{t in G : <t> conjugate to C} / #G) L by at most E.        *)
(*                                                                           *)
(* For d dividing n the elements y of C with y^d = 1 form a subgroup H_d     *)
(* (CYCLIC_SUBGROUP_TORSION_SUBGROUP). Let w(e) be the number of the pairs   *)
(* (p,g) with g fr(p) g^-1 in C of order e, and c(e) the number of the       *)
(* elements of order e of C. Then F(H_d) is the sum of w(e) and #H_d the sum *)
(* of c(e) over the divisors e of d (CARD_CONJUGATES_IN_TORSION_NSUM,        *)
(* CARD_RESTRICT_POW_EQ_ID), so the divisor sums of w(e) - c(e) L are at     *)
(* most E in absolute value, and |w(n) - c(n) L| <= n E by FROB_MOBIUS. Now  *)
(* w(n) is #N times the number of the p in question, for the normalizer N of *)
(* C (CARD_CONJUGATES_INTO_CYCLIC_GENERATORS), c(n) / #N is the density      *)
(* (CARD_CYCLIC_SUBGROUP_DIVISION), and n = #C <= #N as C lies in N.         *)
(* ------------------------------------------------------------------------- *)

let FROB_COUNT_CYCLIC = prove
 (`!G (a:A) (S:B->bool) fr L E.
        FINITE(group_carrier G) /\ a IN group_carrier G /\ FINITE S /\
        (!p. p IN S ==> fr p IN group_carrier G) /\
        (!H. H subgroup_of G /\
             H SUBSET group_carrier(subgroup_generated G {a})
             ==> abs(&(nsum S (\p. CARD {g | g IN group_carrier G /\
                                            group_conjugation G g (fr p)
                                            IN H})) -
                     &(CARD H) * L) <= E)
        ==> abs(&(CARD {p | p IN S /\
                            ?g. g IN group_carrier G /\
                                group_carrier(subgroup_generated G {fr p}) =
                                IMAGE (group_conjugation G g)
                                      (group_carrier
                                        (subgroup_generated G {a}))}) -
                &(CARD {t | t IN group_carrier G /\
                            ?g. g IN group_carrier G /\
                                group_carrier(subgroup_generated G {t}) =
                                IMAGE (group_conjugation G g)
                                      (group_carrier
                                        (subgroup_generated G {a}))}) /
                &(CARD(group_carrier G)) * L) <= E`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hyp"))))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {a:A}) subgroup_of G /\
    group_carrier(subgroup_generated G {a}) SUBSET group_carrier G /\
    FINITE(group_carrier(subgroup_generated G {a})) /\
    ~(group_element_order G a = 0) /\
    group_element_order G a
    <= CARD(group_normalizer G (group_carrier(subgroup_generated G {a}))) /\
    ~(CARD(group_carrier G) = 0)`
  MP_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO; CARD_EQ_0;
                 GROUP_CARRIER_NONEMPTY] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM CARD_CYCLIC_SUBGROUP_ORDER] THEN
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[FINITE_GROUP_NORMALIZER; GROUP_NORMALIZER_SUBSET;
                   SUBGROUP_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] CARD_CYCLIC_SUBGROUP_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = group_carrier(subgroup_generated G {a:A})` THEN
  ABBREV_TAC `n = group_element_order G (a:A)` THEN
  ABBREV_TAC `NN = CARD(group_normalizer G (C:A->bool))` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [USE_THEN "hyp" (MP_TAC o SPEC `C:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\e. &(nsum (S:B->bool)
            (\p. CARD {g | g IN group_carrier G /\
                           group_conjugation G g ((fr:B->A) p) IN
                           {y | y IN C /\ group_element_order G y = e}})) -
         &(CARD {y | y IN (C:A->bool) /\ group_element_order G y = e}) * L`;
    `\d. sum {e | e divides d}
          (\e. &(nsum (S:B->bool)
                  (\p. CARD {g | g IN group_carrier G /\
                                 group_conjugation G g ((fr:B->A) p) IN
                                 {y | y IN C /\
                                      group_element_order G y = e}})) -
               &(CARD {y | y IN (C:A->bool) /\
                           group_element_order G y = e}) * L)`;
    `n:num`; `E:real`] FROB_MOBIUS) THEN
  ASM_SIMP_TAC[LE_1] THEN ANTS_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_RMUL; FINITE_DIVISORS; GSYM REAL_OF_NUM_SUM] THEN
    SUBGOAL_THEN
     `nsum {e | e divides d}
           (\e. nsum (S:B->bool)
                 (\p. CARD {g | g IN group_carrier G /\
                                group_conjugation G g ((fr:B->A) p) IN
                                {y | y IN C /\
                                     group_element_order G y = e}})) =
      nsum S (\p. CARD {g | g IN group_carrier G /\
                            group_conjugation G g (fr p) IN
                            {y | y IN C /\ group_pow G y d = group_id G}})`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_DIVISORS] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_CONJUGATES_IN_TORSION_NSUM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CARD_RESTRICT_POW_EQ_ID] THEN
    REMOVE_THEN "hyp" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    EXPAND_TAC "C" THEN MATCH_MP_TAC CYCLIC_SUBGROUP_TORSION_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (S:B->bool)
         (\p. CARD {g | g IN group_carrier G /\
                        group_conjugation G g ((fr:B->A) p) IN
                        {y | y IN C /\ group_element_order G y = n}}) =
    NN * CARD {p | p IN S /\
                   ?g. g IN group_carrier G /\
                       group_carrier(subgroup_generated G {fr p}) =
                       IMAGE (group_conjugation G g) C}`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `nsum (S:B->bool)
           (\p. if ?g. g IN group_carrier G /\
                       group_carrier(subgroup_generated G {(fr:B->A) p}) =
                       IMAGE (group_conjugation G g) C
                then NN else 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["NN"; "C"; "n"] THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CARD_CONJUGATES_INTO_CYCLIC_GENERATORS THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT] THEN
      MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(NN = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD {t | t IN group_carrier G /\
                ?g. g IN group_carrier G /\
                    group_carrier(subgroup_generated G {t}) =
                    IMAGE (group_conjugation G g) (C:A->bool)}) /
    &(CARD(group_carrier G)) =
    &(CARD {y | y IN C /\ group_element_order G y = n}) / &NN`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `x * y = z * u /\ ~(y = &0) /\ ~(z = &0) ==> x / z = u / y`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&NN` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  TRANS_TAC REAL_LE_TRANS `&n * E` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= b ==> a' = a ==> a' <= b`)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM REAL_ABS_NUM] THEN
    REWRITE_TAC[GSYM REAL_ABS_MUL] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(NN = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The base field. If l is a number field and Galois over k by the embedding *)
(* h, then k is a number field, l is finite over k, and [k:Q] <= [l:Q] by    *)
(* the tower law.                                                            *)
(* ------------------------------------------------------------------------- *)

let FROB_BASE_FIELD = prove
 (`!(h:A->B) k l.
        number_field l /\ galois_extension(k,l) h
        ==> field k /\ number_field k /\ ring_homomorphism(k,l) h /\
            finite_extension(k,l) h /\
            extension_degree (subfield_generated k {},k) I
            <= extension_degree (subfield_generated l {},l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field k /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  ASM_CASES_TAC `extension_degree(k,l) (h:A->B) = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THENL [ARITH_TAC; DISCH_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The fixed field M of a subgroup H of the Galois group of l over k, as an  *)
(* extension of k inside l: it is a number field with k embedded by h, the   *)
(* degree of l over M is #H (GALOIS_GROUP_FIXED_FIELD,                       *)
(* GALOIS_CORRESPONDENCE_DEGREE), and [M:k] #H = [l:k], as the group has     *)
(* [l:k] elements (GALOIS_EXTENSION_EQ_CARD).                                *)
(* ------------------------------------------------------------------------- *)

let FROB_FIXED_FIELD_BASE = prove
 (`!(h:A->B) k l H.
        number_field l /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> field k /\ number_field k /\ ring_homomorphism(k,l) h /\
            number_field(subfield_generated l (fixed_field l H)) /\
            ring_homomorphism(k,subfield_generated l (fixed_field l H)) h /\
            ring_homomorphism(subfield_generated l (fixed_field l H),l) I /\
            extension_degree(subfield_generated l (fixed_field l H),l) I =
            CARD H /\
            extension_degree(k,subfield_generated l (fixed_field l H)) h *
            CARD H =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] FROB_BASE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field l H:B->bool`]
    NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `fixed_field l H:B->bool`]
    GALOIS_CORRESPONDENCE_DEGREE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The degree and the discriminant of the fixed field M of H:                *)
(* #H [M:Q] = [l:Q] by the tower law, and #H log d_M <= log d_l, as the      *)
(* power d_M^[l:M] divides d_l (NUMBER_FIELD_DISCRIMINANT_POW_DIVIDES) and   *)
(* d_l is not 0.                                                             *)
(* ------------------------------------------------------------------------- *)

let FROB_FIXED_FIELD = prove
 (`!(h:A->B) k l H.
        number_field l /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h
        ==> number_field(subfield_generated l (fixed_field l H)) /\
            CARD H *
            extension_degree
             (subfield_generated (subfield_generated l (fixed_field l H)) {},
              subfield_generated l (fixed_field l H)) I =
            extension_degree (subfield_generated l {},l) I /\
            &(CARD H) *
            log(abs(real_of_int(number_field_discriminant
                                 (subfield_generated l (fixed_field l H)))))
            <= log(abs(real_of_int(number_field_discriminant l)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FROB_FIXED_FIELD_BASE) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (H:(B->B)->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `l:B ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  MP_TAC(ISPEC `M:B ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`]
    NUMBER_FIELD_DISCRIMINANT_POW_DIVIDES) THEN
  MP_TAC(ISPECL [`M:B ring`; `l:B ring`; `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[int_le; int_eq; int_abs_th; int_pow_th; int_of_num_th;
              REAL_ABS_POW] THEN
  DISCH_THEN(fun th -> REPEAT DISCH_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[GSYM LOG_POW; GSYM REAL_ABS_NZ] THEN DISCH_TAC THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_SIMP_TAC[REAL_POW_LT; GSYM REAL_ABS_NZ]);;

(* ------------------------------------------------------------------------- *)
(* A number field has finitely many nonzero prime ideals of norm at most x,  *)
(* for a real number x, and of a given norm m: they are among those of norm  *)
(* at most c, for a natural number c >= x or for c = m                       *)
(* (NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM).                          *)
(* ------------------------------------------------------------------------- *)

let FROB_FINITE_PRIME_IDEALS = prove
 (`!k:A ring.
        number_field k
        ==> (!x. FINITE {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\
                             &(ideal_norm (ring_of_integers k) P) <= x}) /\
            (!m. FINITE {P | prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\
                             ideal_norm (ring_of_integers k) P = m})`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN
    X_CHOOSE_TAC `c:num` (SPEC `x:real` REAL_ARCH_SIMPLE);
    X_GEN_TAC `c:num`] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)}) /\
         ideal_norm (ring_of_integers k) P <= c}` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM REAL_OF_NUM_LE] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A sum over the nonzero prime ideals p of prime norm at most x with a      *)
(* property U, taken norm by norm: it is the sum over the prime numbers      *)
(* m <= x of the sums over the p with the property of norm m (NSUM_GROUP).   *)
(* The set of these p is finite.                                             *)
(* ------------------------------------------------------------------------- *)

let FROB_NSUM_NORM_PRIME = prove
 (`!(k:A ring) U (f:(A->bool)->num) x.
        number_field k
        ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k}) /\ U p /\
                        prime(ideal_norm (ring_of_integers k) p) /\
                        &(ideal_norm (ring_of_integers k) p) <= x} /\
            nsum {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\ U p /\
                      prime(ideal_norm (ring_of_integers k) p) /\
                      &(ideal_norm (ring_of_integers k) p) <= x} f =
            nsum {m | prime m /\ &m <= x}
                 (\m. nsum {p | prime_ideal (ring_of_integers k) p /\
                                ~(p = {ring_0 k}) /\ U p /\
                                ideal_norm (ring_of_integers k) p = m} f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
           &(ideal_norm (ring_of_integers k) p) <= x}` THEN
    ASM_SIMP_TAC[FROB_FINITE_PRIME_IDEALS] THEN SET_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`ideal_norm (ring_of_integers (k:A ring))`; `f:(A->bool)->num`;
    `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
          U p /\ prime(ideal_norm (ring_of_integers k) p) /\
          &(ideal_norm (ring_of_integers k) p) <= x}`;
    `{m | prime m /\ &m <= x}`] NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite identity for a subgroup H of the Galois group G of l over k,   *)
(* with the fixed field M, at a prime number m. The prime ideals of M of     *)
(* norm m lie above the prime ideals p of k of norm m, with the residue      *)
(* degree one over p (NUMBER_FIELD_PRIME_NORM_CARD); above an unramified p   *)
(* there are #{g in G : g fr(p) g^-1 in H} / #H of them, for the Frobenius   *)
(* element fr(p) at a prime ideal of l above p                               *)
(* (NUMBER_FIELD_FIXED_FIELD_DEGREE_ONE_CARD). So #H times the number of the *)
(* prime ideals of M of norm m is the sum of #{g : g fr(p) g^-1 in H} over   *)
(* the unramified p of norm m, plus #H times the number of the prime ideals  *)
(* of M of residue degree one above the other p of norm m.                   *)
(* ------------------------------------------------------------------------- *)

let FROB_SUBGROUP_IDENTITY = prove
 (`!(h:A->B) k l H fr m.
        number_field l /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             unramified (ring_of_integers k,ring_of_integers l) h p
             ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                     IMAGE h p SUBSET Q /\
                     fr p =
                     frobenius_element (k,l) h (ring_of_integers l) Q) /\
        prime m
        ==> CARD H *
            CARD {P | prime_ideal
                       (ring_of_integers
                         (subfield_generated l (fixed_field l H))) P /\
                      ~(P = {ring_0
                              (subfield_generated l (fixed_field l H))}) /\
                      ideal_norm
                       (ring_of_integers
                         (subfield_generated l (fixed_field l H))) P = m} =
            nsum {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      unramified (ring_of_integers k,ring_of_integers l) h p /\
                      ideal_norm (ring_of_integers k) p = m}
                 (\p. CARD {g | g IN group_carrier(galois_group(k,l) h) /\
                                group_conjugation (galois_group(k,l) h) g
                                  (fr p) IN H}) +
            CARD H *
            nsum {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      ideal_norm (ring_of_integers k) p = m /\
                      ~unramified (ring_of_integers k,ring_of_integers l) h p}
                 (\p. CARD {P | prime_ideal
                                 (ring_of_integers
                                   (subfield_generated l (fixed_field l H)))
                                 P /\
                                IMAGE h p SUBSET P /\
                                residue_degree
                                 (ring_of_integers k,
                                  ring_of_integers
                                   (subfield_generated l (fixed_field l H)))
                                 h P = 1})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fr")
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    FROB_FIXED_FIELD_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        unramified (ring_of_integers k,ring_of_integers l) h p
        ==> CARD {g | g IN group_carrier(galois_group(k,l) (h:A->B)) /\
                      group_conjugation (galois_group(k,l) h) g (fr p) IN H} =
            CARD H *
            CARD {P | prime_ideal
                       (ring_of_integers
                         (subfield_generated l (fixed_field l H))) P /\
                      IMAGE h p SUBSET P /\
                      residue_degree
                       (ring_of_integers k,
                        ring_of_integers
                         (subfield_generated l (fixed_field l H)))
                       h P = 1}`
  (LABEL_TAC "bridge") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "fr" (MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NUMBER_FIELD_FIXED_FIELD_DEGREE_ONE_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (H:(B->B)->bool))` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `M:B ring`; `m:num`]
    NUMBER_FIELD_PRIME_NORM_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NSUM_LMUL] THEN
  MP_TAC(ISPECL
   [`{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ideal_norm (ring_of_integers k) (p:A->bool) = m}`;
    `unramified (ring_of_integers k,ring_of_integers l) (h:A->B)`;
    `\p. CARD(H:(B->B)->bool) *
         CARD {P | prime_ideal (ring_of_integers (M:B ring)) P /\
                   IMAGE (h:A->B) p SUBSET P /\
                   residue_degree (ring_of_integers k,ring_of_integers M)
                     h P = 1}`;
    `\p. CARD(H:(B->B)->bool) *
         CARD {P | prime_ideal (ring_of_integers (M:B ring)) P /\
                   IMAGE (h:A->B) p SUBSET P /\
                   residue_degree (ring_of_integers k,ring_of_integers M)
                     h P = 1}`] NSUM_CASES) THEN
  ASM_SIMP_TAC[FROB_FINITE_PRIME_IDEALS; COND_ID] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
   [MATCH_MP_TAC(MESON[NSUM_EQ]
     `(s:Z->bool) = t /\ (!x. x IN t ==> f x = g x)
      ==> nsum s f = nsum t g`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN REMOVE_THEN "bridge" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The choice of the Frobenius elements. For every unramified prime ideal p  *)
(* of k choose a prime ideal Q of l above p, with <Frob_Q> conjugate to <a>  *)
(* if some prime ideal above p has that, and let fr(p) = Frob_Q. Then fr(p)  *)
(* is in G (NUMBER_FIELD_FROBENIUS_ELEMENT: it lies in the decomposition     *)
(* group of Q), and <fr(p)> is conjugate to <a> if and only if <Frob_Q> is   *)
(* so for some Q above p. No independence of the choice is needed.           *)
(* ------------------------------------------------------------------------- *)

let FROB_FROBENIUS_CHOICE = prove
 (`!(h:A->B) k l a.
        number_field l /\ galois_extension(k,l) h
        ==> ?fr. !p. prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\
                     unramified (ring_of_integers k,ring_of_integers l) h p
                     ==> (?Q. prime_ideal (ring_of_integers l) Q /\
                              IMAGE h p SUBSET Q /\
                              fr p =
                              frobenius_element (k,l) h
                                (ring_of_integers l) Q) /\
                         fr p IN group_carrier(galois_group(k,l) h) /\
                         ((?g. g IN group_carrier(galois_group(k,l) h) /\
                               group_carrier
                                (subgroup_generated (galois_group(k,l) h)
                                  {fr p}) =
                               IMAGE (group_conjugation
                                       (galois_group(k,l) h) g)
                                     (group_carrier
                                       (subgroup_generated
                                         (galois_group(k,l) h) {a}))) <=>
                          (?Q g. prime_ideal (ring_of_integers l) Q /\
                                 IMAGE h p SUBSET Q /\
                                 g IN group_carrier(galois_group(k,l) h) /\
                                 group_carrier
                                  (subgroup_generated (galois_group(k,l) h)
                                    {frobenius_element (k,l) h
                                      (ring_of_integers l) Q}) =
                                 IMAGE (group_conjugation
                                         (galois_group(k,l) h) g)
                                       (group_carrier
                                         (subgroup_generated
                                           (galois_group(k,l) h) {a}))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FROB_BASE_FIELD) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q IN
            group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED; weakly_unramified];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[DECOMPOSITION_GROUP] THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?Q g. prime_ideal (ring_of_integers l) Q /\
          IMAGE (h:A->B) p SUBSET Q /\
          g IN group_carrier(galois_group(k,l) h) /\
          group_carrier(subgroup_generated (galois_group(k,l) h)
           {frobenius_element (k,l) h (ring_of_integers l) Q}) =
          IMAGE (group_conjugation (galois_group(k,l) h) g)
                (group_carrier
                  (subgroup_generated (galois_group(k,l) h) {a}))` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `Q:B->bool` (X_CHOOSE_THEN `g:B->B`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [EXISTS_TAC `Q:B->bool`; EXISTS_TAC `g:B->B`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The lemmas so far use HOL Light alone; the rest uses the theorems of      *)
(* Extras/prime_ideal_theorem.ml, Extras/least_prime_ideal.ml and            *)
(* Extras/ramified_primes.ml.                                                *)
(*                                                                           *)
(* The nonzero prime ideals of norm at most x whose norm is not a prime      *)
(* number are at most 72 [k:Q] sqrt(x) in number: the number of all prime    *)
(* ideals of norm at most x exceeds the sum over the primes m <= x of the    *)
(* numbers of the prime ideals of norm m by at most that                     *)
(* (LPI_NORM_PRIME_COUNT), and the sum is the number of the prime ideals of  *)
(* prime norm at most x.                                                     *)
(* ------------------------------------------------------------------------- *)

let FROB_NONPRIME_NORM_CARD = prove
 (`!(k:A ring) x.
        number_field k /\ &1 <= x
        ==> &(CARD {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        &(ideal_norm (ring_of_integers k) P) <= x /\
                        ~prime(ideal_norm (ring_of_integers k) P)})
            <= &72 * &(extension_degree (subfield_generated k {},k) I) *
               sqrt x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`] LPI_NORM_PRIME_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `a = s + b ==> a <= s + c ==> b <= c`) THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUM; FINITE_PRIMES_LE_REAL; REAL_OF_NUM_ADD;
           REAL_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `\p:A->bool. T`; `\p:A->bool. 1`; `x:real`]
    FROB_NSUM_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FROB_FINITE_PRIME_IDEALS] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_UNION_EQ THEN ASM_SIMP_TAC[FROB_FINITE_PRIME_IDEALS] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hence at a prime number m the sum of #{g : g fr(p) g^-1 in H} over the    *)
(* unramified p of norm m is #H times the number of the prime ideals of M of *)
(* norm m, up to 2 v_m(d_l). There are at most [M:k] prime ideals of M above *)
(* a prime ideal p of k (NUMBER_FIELD_CARD_PRIME_IDEALS_ABOVE), and          *)
(* #H [M:k] = [l:k]; so the last term of the identity is at most [l:k] times *)
(* the number of the p of norm m that are not unramified in l, which is at   *)
(* most 2 v_m(d_l) (RMP_GALOIS_RAMIFIED_CARD).                               *)
(* ------------------------------------------------------------------------- *)

let FROB_SUBGROUP_NORM_PRIME = prove
 (`!(h:A->B) k l H fr m.
        number_field l /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             unramified (ring_of_integers k,ring_of_integers l) h p
             ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                     IMAGE h p SUBSET Q /\
                     fr p =
                     frobenius_element (k,l) h (ring_of_integers l) Q) /\
        prime m
        ==> nsum {p | prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}) /\
                      unramified (ring_of_integers k,ring_of_integers l) h p /\
                      ideal_norm (ring_of_integers k) p = m}
                 (\p. CARD {g | g IN group_carrier(galois_group(k,l) h) /\
                                group_conjugation (galois_group(k,l) h) g
                                  (fr p) IN H})
            <= CARD H *
               CARD {P | prime_ideal
                          (ring_of_integers
                            (subfield_generated l (fixed_field l H))) P /\
                         ~(P = {ring_0
                                 (subfield_generated l (fixed_field l H))}) /\
                         ideal_norm
                          (ring_of_integers
                            (subfield_generated l (fixed_field l H))) P = m} /\
            CARD H *
            CARD {P | prime_ideal
                       (ring_of_integers
                         (subfield_generated l (fixed_field l H))) P /\
                      ~(P = {ring_0
                              (subfield_generated l (fixed_field l H))}) /\
                      ideal_norm
                       (ring_of_integers
                         (subfield_generated l (fixed_field l H))) P = m}
            <= nsum {p | prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k}) /\
                         unramified (ring_of_integers k,ring_of_integers l)
                           h p /\
                         ideal_norm (ring_of_integers k) p = m}
                    (\p. CARD {g | g IN group_carrier(galois_group(k,l) h) /\
                                   group_conjugation (galois_group(k,l) h) g
                                     (fr p) IN H}) +
               2 * index m (num_of_int(abs(number_field_discriminant l)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FROB_SUBGROUP_IDENTITY) THEN
  REWRITE_TAC[LE_ADD; LE_ADD_LCANCEL] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    FROB_FIXED_FIELD_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:num`]
    RMP_GALOIS_RAMIFIED_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `a:num <= b ==> b <= c ==> a <= c`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (H:(B->B)->bool))` THEN
  SUBGOAL_THEN
   `FINITE {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                ideal_norm (ring_of_integers k) p = m /\
                ~unramified (ring_of_integers k,ring_of_integers l)
                  (h:A->B) p}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 (k:A ring)}) /\
           ideal_norm (ring_of_integers k) p = m}` THEN
    ASM_SIMP_TAC[FROB_FINITE_PRIME_IDEALS] THEN SET_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(a * b) * c:num = c * b * a`] THEN
  ASM_SIMP_TAC[GSYM NSUM_CONST; GSYM NSUM_LMUL] THEN
  MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_CARD_PRIME_IDEALS_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE
   `a:num <= b ==> x <= b /\ b <= c ==> a <= c`) THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum for a subgroup. For a subgroup H of the Galois group G of l over  *)
(* k and Frobenius elements fr(p), the sum of #{g in G : g fr(p) g^-1 in H}  *)
(* over the unramified p of k of prime norm at most x is #H Li(x) up to      *)
(* C sqrt(x) log(d_l x^[l:Q]), with one constant C for all l, k and H. Taken *)
(* norm by norm (FROB_NSUM_NORM_PRIME), the sum is #H times the number of    *)
(* the prime ideals of prime norm at most x of the fixed field M of H, up to *)
(* twice the sum of v_m(d_l) over the primes m <= x                          *)
(* (FROB_SUBGROUP_NORM_PRIME), which is at most 4 log d_l                    *)
(* (LPI_DISCRIMINANT_INDEX_SUM). That number differs from the number of all  *)
(* prime ideals of M of norm at most x by at most 72 [M:Q] sqrt(x)           *)
(* (LPI_NORM_PRIME_COUNT), and the latter is Li(x) up to                     *)
(* C0 sqrt(x) log(d_M x^[M:Q]) (PRIME_IDEAL_THEOREM for M, a field with      *)
(* elements of the type of those of l). As #H [M:Q] = [l:Q] and              *)
(* #H log d_M <= log d_l (FROB_FIXED_FIELD), the three errors together are   *)
(* at most (|C0| + 148) sqrt(x) log(d_l x^[l:Q]).                            *)
(* ------------------------------------------------------------------------- *)

let FROB_SUBGROUP_COUNT = prove
 (`?C. !(h:A->B) k l H fr x.
        number_field l /\ galois_extension(k,l) h /\
        H subgroup_of galois_group(k,l) h /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             unramified (ring_of_integers k,ring_of_integers l) h p
             ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                     IMAGE h p SUBSET Q /\
                     fr p =
                     frobenius_element (k,l) h (ring_of_integers l) Q) /\
        &2 <= x
        ==> abs(&(nsum {p | prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 k}) /\
                            unramified (ring_of_integers k,ring_of_integers l)
                              h p /\
                            prime(ideal_norm (ring_of_integers k) p) /\
                            &(ideal_norm (ring_of_integers k) p) <= x}
                       (\p. CARD {g | g IN group_carrier
                                             (galois_group(k,l) h) /\
                                      group_conjugation (galois_group(k,l) h)
                                        g (fr p) IN H})) -
                &(CARD H) *
                real_integral (real_interval[&2,x]) (\t. inv(log t)))
            <= C * sqrt x *
               log(abs(real_of_int(number_field_discriminant l)) *
                   x pow (extension_degree (subfield_generated l {},l) I))`,
  X_CHOOSE_TAC `C0:real` (INST_TYPE [`:B`,`:A`] PRIME_IDEAL_THEOREM) THEN
  EXISTS_TAC `abs C0 + &148` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fr")
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    FROB_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`]
    FROB_FIXED_FIELD_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `unramified (ring_of_integers k,ring_of_integers l) (h:A->B)`;
    `\p. CARD {g | g IN group_carrier(galois_group(k,l) (h:A->B)) /\
                   group_conjugation (galois_group(k,l) h) g
                     ((fr:(A->bool)->B->B) p) IN H}`;
    `x:real`] FROB_NSUM_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SIMP_TAC[REAL_OF_NUM_SUM; FINITE_PRIMES_LE_REAL] THEN
  ABBREV_TAC `M = subfield_generated l (fixed_field l (H:(B->B)->bool))` THEN
  MAP_EVERY ABBREV_TAC
   [`Wx = sum {m | prime m /\ &m <= x}
             (\m. &(nsum {p | prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k}) /\
                              unramified
                               (ring_of_integers k,ring_of_integers l)
                               (h:A->B) p /\
                              ideal_norm (ring_of_integers k) p = m}
                         (\p. CARD {g | g IN group_carrier
                                               (galois_group(k,l) h) /\
                                        group_conjugation
                                         (galois_group(k,l) h) g
                                         ((fr:(A->bool)->B->B) p) IN H})))`;
    `cx = sum {p | prime p /\ &p <= x}
             (\p. &(CARD {P | prime_ideal (ring_of_integers (M:B ring)) P /\
                              ~(P = {ring_0 M}) /\
                              ideal_norm (ring_of_integers M) P = p}))`;
    `vx = sum {p | prime p /\ &p <= x}
             (\p. &(index p (num_of_int(abs(number_field_discriminant
                                              (l:B ring))))))`] THEN
  SUBGOAL_THEN
   `Wx <= &(CARD(H:(B->B)->bool)) * cx /\ &(CARD H) * cx <= Wx + &2 * vx`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Wx"; "cx"; "vx"] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    SIMP_TAC[GSYM SUM_ADD; FINITE_PRIMES_LE_REAL] THEN
    CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL; IN_ELIM_THM] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `H:(B->B)->bool`;
                   `fr:(A->bool)->B->B`; `m:num`]
      FROB_SUBGROUP_NORM_PRIME) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`M:B ring`; `x:real`]) THEN
  MP_TAC(ISPECL [`M:B ring`; `x:real`] LPI_NORM_PRIME_COUNT) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:real`] LPI_DISCRIMINANT_INDEX_SUM) THEN
  MP_TAC(ISPECL [`M:B ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= x /\ &1 <= sqrt x /\ &1 / &2 <= log x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&2`; `x:real`] LOG_MONO_LE_IMP) THEN
      MP_TAC LOG_2_BOUNDS THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY ABBREV_TAC
   [`dl = log(abs(real_of_int(number_field_discriminant (l:B ring))))`;
    `dM = log(abs(real_of_int(number_field_discriminant (M:B ring))))`;
    `nl = extension_degree (subfield_generated (l:B ring) {},l) I`;
    `nM = extension_degree (subfield_generated (M:B ring) {},M) I`;
    `li = real_integral (real_interval[&2,x]) (\t. inv(log t))`;
    `pM = &(CARD {P | prime_ideal (ring_of_integers (M:B ring)) P /\
                      ~(P = {ring_0 M}) /\
                      &(ideal_norm (ring_of_integers M) P) <= x})`;
    `hh = &(CARD(H:(B->B)->bool))`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= hh /\ hh * &nM = &nl` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN
    REWRITE_TAC[REAL_POS; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hh * cx <= hh * pM /\
    hh * pM <= hh * cx + &72 * &nl * sqrt x /\
    abs(hh * pM - hh * li) <= abs C0 * sqrt x * (dl + &nl * log x) /\
    &nl * sqrt x <= &2 * sqrt x * (dl + &nl * log x) /\
    dl <= sqrt x * (dl + &nl * log x)`
  MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    UNDISCH_THEN `hh * &nM = &nl` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH
     `a * c + &72 * (a * n) * r = a * (c + &72 * n * r)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`] THEN
    TRANS_TAC REAL_LE_TRANS
     `hh * abs C0 * sqrt x * (dM + &nM * log x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `a <= c * y ==> c * y <= c' * y ==> a <= c' * y`)) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      UNDISCH_THEN `hh * &nM = &nl` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_ARITH
       `h * c * r * (d + n * y) = (c * r) * (h * d + (h * n) * y)`] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`&nl:real`; `log x - &1 / &2`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    REWRITE_TAC[REAL_ARITH
     `n * r <= &2 * r * y <=> r * n <= r * &2 * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`&nl:real`; `log x`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= y /\ &1 * (d + y) <= r * (d + y) ==> d <= r * (d + y)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of Frobenius with the error term. With Frobenius elements     *)
(* fr(p) as in FROB_FROBENIUS_CHOICE and S the set of the unramified p of    *)
(* prime norm at most x, FROB_SUBGROUP_COUNT gives the hypothesis of         *)
(* FROB_COUNT_CYCLIC for L = Li(x) and E = C1 sqrt(x) log(d_l x^[l:Q]). So   *)
(* the number of the p in S with <fr(p)> conjugate to <a> is the density     *)
(* times Li(x) up to E. These are the p of prime norm of the set of the      *)
(* theorem; the others have a norm at most x that is not a prime, and are at *)
(* most 72 [k:Q] sqrt(x) <= 144 sqrt(x) log(d_l x^[l:Q]) in number           *)
(* (FROB_NONPRIME_NORM_CARD).                                                *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_DENSITY_ERH = prove
 (`?C. !(h:A->B) k l a x.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h) /\ &2 <= x
        ==> abs(&(CARD {p | prime_ideal (ring_of_integers k) p /\
                            ~(p = {ring_0 k}) /\
                            &(ideal_norm (ring_of_integers k) p) <= x /\
                            unramified (ring_of_integers k,ring_of_integers l)
                              h p /\
                            ?Q g. prime_ideal (ring_of_integers l) Q /\
                                  IMAGE h p SUBSET Q /\
                                  g IN group_carrier(galois_group(k,l) h) /\
                                  group_carrier
                                   (subgroup_generated (galois_group(k,l) h)
                                     {frobenius_element (k,l) h
                                       (ring_of_integers l) Q}) =
                                  IMAGE (group_conjugation
                                          (galois_group(k,l) h) g)
                                        (group_carrier
                                          (subgroup_generated
                                            (galois_group(k,l) h) {a}))}) -
                &(CARD {t | t IN group_carrier(galois_group(k,l) h) /\
                            ?g. g IN group_carrier(galois_group(k,l) h) /\
                                group_carrier
                                 (subgroup_generated (galois_group(k,l) h)
                                   {t}) =
                                IMAGE (group_conjugation
                                        (galois_group(k,l) h) g)
                                      (group_carrier
                                        (subgroup_generated
                                          (galois_group(k,l) h) {a}))}) /
                &(CARD(group_carrier(galois_group(k,l) h))) *
                real_integral (real_interval[&2,x]) (\t. inv(log t)))
            <= C * sqrt x *
               log(abs(real_of_int(number_field_discriminant l)) *
                   x pow (extension_degree (subfield_generated l {},l) I))`,
  X_CHOOSE_TAC `C1:real` FROB_SUBGROUP_COUNT THEN
  EXISTS_TAC `C1 + &144` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] FROB_BASE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:B->B`]
    FROB_FROBENIUS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fr:(A->bool)->B->B` (LABEL_TAC "fr")) THEN
  MP_TAC(ISPECL
   [`galois_group(k,l) (h:A->B)`; `a:B->B`;
    `{p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p /\
          prime(ideal_norm (ring_of_integers k) p) /\
          &(ideal_norm (ring_of_integers k) p) <= x}`;
    `fr:(A->bool)->B->B`;
    `real_integral (real_interval[&2,x]) (\t. inv(log t))`;
    `C1 * sqrt x *
     log(abs(real_of_int(number_field_discriminant (l:B ring))) *
         x pow (extension_degree (subfield_generated l {},l) I))`]
   FROB_COUNT_CYCLIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`;
        `unramified (ring_of_integers k,ring_of_integers l) (h:A->B)`;
        `\p:A->bool. 0`; `x:real`] FROB_NSUM_NORM_PRIME) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REMOVE_THEN "fr" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `H:(B->B)->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "fr" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`SS = {p | p IN
               {p | prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k}) /\
                    unramified (ring_of_integers k,ring_of_integers l)
                      (h:A->B) p /\
                    prime(ideal_norm (ring_of_integers k) p) /\
                    &(ideal_norm (ring_of_integers k) p) <= x} /\
               ?g. g IN group_carrier(galois_group(k,l) h) /\
                   group_carrier
                    (subgroup_generated (galois_group(k,l) h)
                      {(fr:(A->bool)->B->B) p}) =
                   IMAGE (group_conjugation (galois_group(k,l) h) g)
                         (group_carrier
                           (subgroup_generated (galois_group(k,l) h) {a}))}`;
    `TT = {p | prime_ideal (ring_of_integers k) p /\
               ~(p = {ring_0 k}) /\
               &(ideal_norm (ring_of_integers k) p) <= x /\
               unramified (ring_of_integers k,ring_of_integers l)
                 (h:A->B) p /\
               ?Q g. prime_ideal (ring_of_integers l) Q /\
                     IMAGE h p SUBSET Q /\
                     g IN group_carrier(galois_group(k,l) h) /\
                     group_carrier
                      (subgroup_generated (galois_group(k,l) h)
                        {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                     IMAGE (group_conjugation (galois_group(k,l) h) g)
                           (group_carrier
                             (subgroup_generated
                               (galois_group(k,l) h) {a}))}`;
    `NP = {p | prime_ideal (ring_of_integers k) p /\
               ~(p = {ring_0 (k:A ring)}) /\
               &(ideal_norm (ring_of_integers k) p) <= x /\
               ~prime(ideal_norm (ring_of_integers k) p)}`] THEN
  SUBGOAL_THEN
   `((SS:(A->bool)->bool) SUBSET TT /\ TT SUBSET SS UNION NP) /\
    FINITE TT /\ FINITE NP`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SS"; "TT"; "NP"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:Z. P x ==> Q x) /\ (!x. Q x ==> P x \/ R x)
        ==> {x | P x} SUBSET {x | Q x} /\
            {x | Q x} SUBSET {x | P x} UNION {x | R x}`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN
      REMOVE_THEN "fr" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_CASES_TAC `prime_ideal (ring_of_integers k) (p:A->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `p = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC
       `unramified (ring_of_integers k,ring_of_integers l) (h:A->B) p` THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
      CONV_TAC TAUT;
      CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{p | prime_ideal (ring_of_integers k) p /\
             ~(p = {ring_0 (k:A ring)}) /\
             &(ideal_norm (ring_of_integers k) p) <= x}` THEN
      (CONJ_TAC THENL [ASM_SIMP_TAC[FROB_FINITE_PRIME_IDEALS]; SET_TAC[]])];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!cN. cS <= cT /\ cT <= cS + cN /\ cN <= &144 * e
         ==> abs(cS - d) <= c * e ==> abs(cT - d) <= (c + &144) * e`) THEN
  EXISTS_TAC `&(CARD(NP:(A->bool)->bool))` THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `CARD((SS:(A->bool)->bool) UNION NP)` THEN
    SUBGOAL_THEN `FINITE(SS:(A->bool)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_UNION_LE; CARD_SUBSET; FINITE_UNION];
    SUBGOAL_THEN `&0 < x /\ &1 <= x` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:real`] FROB_NONPRIME_NORM_CARD) THEN
    MP_TAC(ISPECL [`l:B ring`; `x:real`] PIT_LOG_DISCRIMINANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    REWRITE_TAC[REAL_ARITH
     `&72 * n * r <= &144 * r * y <=> r * n <= r * &2 * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&2`; `x:real`] LOG_MONO_LE_IMP) THEN
    MP_TAC(ISPECL
     [`&(extension_degree (subfield_generated (l:B ring) {},l) I):real`;
      `log x - &1 / &2`] REAL_LE_MUL) THEN
    MP_TAC LOG_2_BOUNDS THEN
    UNDISCH_TAC
     `extension_degree (subfield_generated (k:A ring) {},k) I
      <= extension_degree (subfield_generated (l:B ring) {},l) I` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For one extension: PIT_FIELD_BOUND for the field l, with the factor       *)
(* sqrt(x): log(d_l x^[l:Q]) <= (log d_l / log 2 + [l:Q]) log x for x >= 2.  *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_DENSITY_ERH_FIELD = prove
 (`!(h:A->B) k l a.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h)
        ==> ?C. !x. &2 <= x
                    ==> abs(&(CARD {p | prime_ideal (ring_of_integers k) p /\
                                        ~(p = {ring_0 k}) /\
                                        &(ideal_norm (ring_of_integers k) p)
                                        <= x /\
                                        unramified
                                         (ring_of_integers k,
                                          ring_of_integers l) h p /\
                                        ?Q g. prime_ideal
                                               (ring_of_integers l) Q /\
                                              IMAGE h p SUBSET Q /\
                                              g IN group_carrier
                                                    (galois_group(k,l) h) /\
                                              group_carrier
                                               (subgroup_generated
                                                 (galois_group(k,l) h)
                                                 {frobenius_element (k,l) h
                                                   (ring_of_integers l) Q}) =
                                              IMAGE (group_conjugation
                                                      (galois_group(k,l) h) g)
                                                    (group_carrier
                                                      (subgroup_generated
                                                        (galois_group(k,l) h)
                                                        {a}))}) -
                            &(CARD {t | t IN group_carrier
                                              (galois_group(k,l) h) /\
                                        ?g. g IN group_carrier
                                                  (galois_group(k,l) h) /\
                                            group_carrier
                                             (subgroup_generated
                                               (galois_group(k,l) h) {t}) =
                                            IMAGE (group_conjugation
                                                    (galois_group(k,l) h) g)
                                                  (group_carrier
                                                    (subgroup_generated
                                                      (galois_group(k,l) h)
                                                      {a}))}) /
                            &(CARD(group_carrier(galois_group(k,l) h))) *
                            real_integral (real_interval[&2,x])
                                          (\t. inv(log t)))
                        <= C * sqrt x * log x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_TAC `C:real` FROBENIUS_DENSITY_ERH THEN
  MATCH_MP_TAC(ISPECL [`l:B ring`; `C:real`] PIT_FIELD_BOUND) THEN
  ASM_SIMP_TAC[SQRT_POS_LE; REAL_ARITH `&2 <= x ==> &0 <= x`]);;

prioritize_real();;
prioritize_num();;
