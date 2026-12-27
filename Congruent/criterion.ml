(* ========================================================================= *)
(* The genus criterion for congruent numbers D = 7 (mod 8): the induction,   *)
(* for a family of points with two properties of the Heegner points.         *)
(*                                                                           *)
(* The criterion (TYZ7_GENUS_CRITERION of Congruent/comparison.ml): a        *)
(* squarefree D = 7 (mod 8) is a congruent number if the sum, over the       *)
(* factorizations D = d0 d1 ... dl with d0 = 7 (mod 8) and an unordered set  *)
(* of factors d1, ..., dl = 1 (mod 8), all greater than 1, of the products   *)
(* g(d0) g(d1) ... g(dl) is odd; g(d) is the number of squares in the ideal  *)
(* class group of Q(sqrt(-d)). It follows from the case n = 7 (mod 8) of     *)
(* Theorem 1.4 of Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus       *)
(* points and congruent number problem", Asian J. Math. 21 (2017) (the       *)
(* first of the two sums there).                                             *)
(*                                                                           *)
(* The theorem of this file, HEEGNER_TRACE_INFINITE_ORDER:                   *)
(*                                                                           *)
(*   !y. heegner_points y /\ heegner_comparison y                            *)
(*       ==> !N. squarefree N /\ (N == 7) (mod 8) /\                         *)
(*               ODD(tyz7_genus_sum genus_class_number N)                    *)
(*               ==> group_element_order (ec_group(tyz_curve complex_ring))  *)
(*                                       (heegner_trace y N) = 0             *)
(*                                                                           *)
(* For a family y of points with the two properties, the sum of the points   *)
(* y N a over all classes a has infinite order when the sum of the           *)
(* criterion for N is odd. The criterion itself is TYZ7_GENUS_CRITERION of   *)
(* Congruent/comparison.ml: it is proved there from this theorem, for the    *)
(* family heegner_y0 of the Heegner points of level 64.                      *)
(*                                                                           *)
(* The two hypotheses are defined in Congruent/inputs.ml. For every          *)
(* squarefree N = 7 (mod 8) and every ideal class a of K_N = Q(sqrt(-N)),    *)
(* y N a is a point with complex coordinates of the curve E: y^2 = x^3 - x.  *)
(* Write Cl_N for the class group of K_N, P(N) for the sum of the y N a      *)
(* over all classes (heegner_trace), Z(N) for the sum over the squares of    *)
(* Cl_N (heegner_genus_point) and X(N,d) for the sum of the chi_d(a) y N a,  *)
(* where chi_d is the genus character of a divisor d of N                    *)
(* (heegner_character_point, genus_character); omega(n) is the number of     *)
(* primes dividing n.                                                        *)
(*                                                                           *)
(* - heegner_points y: there is a point t of order 2 of E such that for      *)
(*   every N                                                                 *)
(*   (1) the y N a are rational over a finite Galois extension of K_N        *)
(*       inside the algebraic numbers, and for the primes P of degree one    *)
(*       of K_N outside a finite set, every automorphism of that extension   *)
(*       over K_N that induces x -> x^N(P) modulo a prime above P maps       *)
(*       y N a to y N (a [P]^-1);                                            *)
(*   (2) complex conjugation maps y N a to t - y N (s^2 a^-1), for a class   *)
(*       s that does not depend on a;                                        *)
(*   (3) for a prime P of K_N above 2, Z(N) and the sum of the y N u over    *)
(*       the coset [P] Cl_N^2 differ by a point of finite order.             *)
(*   These are properties of the Heegner points of the modular curve         *)
(*   X_0(64): y N a is the image, under a parametrization psi of E by        *)
(*   X_0(64) defined over Q, of the point (O, n, [a]), where O is the ring   *)
(*   of integers of K_N and n the sixth power of a prime above 2 (B. Gross,  *)
(*   "Heegner points on X_0(N)", in Modular forms, ed. R. A. Rankin, 1984).  *)
(*   (1) is the main theorem of complex multiplication in the form (4.2)     *)
(*   of that paper, for the Frobenius automorphisms. (2) follows from the    *)
(*   action of complex conjugation and of the canonical involution on        *)
(*   Heegner points, (4.1) and (5.2) there, since psi composed with the      *)
(*   involution is t - psi. (3) follows from a relation between psi, the     *)
(*   2-isogeny from E to the curve y^2 = x^3 + 4 x, which is X_0(32), and    *)
(*   the two degeneracy maps from X_0(64) to X_0(32).                        *)
(*                                                                           *)
(* - heegner_comparison y: for squarefree N = d0 d1 with d0 = 7 (mod 8),     *)
(*   d1 = 1 (mod 8) and d1 > 1 there are an odd M and an integer l such      *)
(*   that M X(N,d1) - 2^omega(d1) l P(d0) has finite order, and l has the    *)
(*   parity of the sum, over the unordered factorizations of d1 into         *)
(*   factors 1 (mod 8) greater than 1, of the products of the g(di)          *)
(*   (tyz1_genus_sum of Congruent/genussums.ml). For the Heegner points      *)
(*   this is a consequence of three theorems: the formula of B. Gross and    *)
(*   D. Zagier ("Heegner points and derivatives of L-series", Invent.        *)
(*   Math. 84 (1986)), by which the canonical heights of X(N,d1) and of      *)
(*   P(d0) are the same constant times sqrt(N) L'(E_d0,1) L(E_d1,1) and      *)
(*   sqrt(d0) L'(E_d0,1) L(E,1), where E_d is the curve y^2 = x^3 - d^2 x;   *)
(*   the theorem of V. Kolyvagin ("Finiteness of E(Q) and Sha(E,Q) for a     *)
(*   subclass of Weil curves", Izv. Akad. Nauk SSSR Ser. Mat. 52 (1988))     *)
(*   that the points of E over K_d0 form a group of rank one if P(d0) has    *)
(*   infinite order, so that the two points are dependent; and Theorem 1.1   *)
(*   of Tian, Yuan and Zhang, by which sqrt(d1) L(E_d1,1) / L(E,1) is        *)
(*   4^omega(d1) times the square of an integer of the parity of the sum.    *)
(*                                                                           *)
(* Both properties are theorems for the family heegner_y0 of the Heegner     *)
(* points of level 64: HEEGNER_POINTS_Y0 (Congruent/heegnergalois.ml) and    *)
(* HEEGNER_COMPARISON_Y0 (Congruent/comparison.ml). The second is proved     *)
(* there without the three theorems just named (doc/ROUTE_H10.md, section    *)
(* 5).                                                                       *)
(*                                                                           *)
(* The proof. Let t be the point of heegner_points and c complex             *)
(* conjugation.                                                              *)
(* - HEEGNER_GENUS_POINT_CONJ: c Z(N) + Z(N) = g(N) t. By (2), since         *)
(*   s^2 a^-1 runs over the squares of Cl_N when a does, and their number    *)
(*   has the parity of g(N). HEEGNER_TRACE_CONJ: c(2 P(N)) = - 2 P(N), in    *)
(*   the same way.                                                           *)
(* - HEEGNER_CHARACTER_SUMS: 2^(omega(N)-1) Z(N) and the sum of the X(N,d)   *)
(*   over the divisors d = 1 (mod 8) of N differ by a point of finite        *)
(*   order. By the principal genus theorem the characters chi_d, d | N,      *)
(*   d = 1 (mod 4), sum to 2^(omega(N)-1) at the squares of Cl_N and to 0    *)
(*   at the other classes; those with d = 5 (mod 8) are the ones with the    *)
(*   value -1 at [P], and (3) shows that their sums X(N,d) add up to a       *)
(*   point of finite order.                                                  *)
(* - HEEGNER_TRACE_INFINITE_ORDER: P(N) has infinite order if the genus      *)
(*   sum S(N) of the criterion is odd. By an induction on N in the manner    *)
(*   of Y. Tian, "Congruent numbers and Heegner points" (in the group of E:  *)
(*   TYZ7_ABSTRACT_INDUCTION of Congruent/induction.ml), a combination R     *)
(*   of the Z(d), d | N, d = 7 (mod 8), satisfies c R + R = S(N) t, and      *)
(*   2^(omega(N)-1) R and m P(N) differ by a point of finite order for an    *)
(*   odd m. The Z(d) lie in a subgroup of E in which the points of 2-power   *)
(*   order have order at most 2 (HEEGNER_GENUS_POINTS_SUBGROUP of            *)
(*   Congruent/genuspoints.ml), and c fixes the points of order at most 2.   *)
(*   So if P(N) had finite order, an odd multiple u of R would satisfy       *)
(*   2 u = O and O = c u + u = t.                                            *)
(* - The criterion (TYZ7_GENUS_CRITERION of Congruent/comparison.ml, whose   *)
(*   header has this last step) uses c(2 P(N)) = - 2 P(N) from above, and    *)
(*   that the points of E over K_N form a subgroup (TYC_IMQ_SUBGROUP).       *)
(* ========================================================================= *)

needs "Elliptic/tyzgenus7.ml";;
needs "Congruent/induction.ml";;
needs "ANT/genus_characters.ml";;
needs "Elliptic/genustheory.ml";;
needs "Congruent/inputs.ml";;
needs "Congruent/imqfield.ml";;
needs "Congruent/galois.ml";;
needs "Congruent/genuspoints.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Sums over a subgroup S of an abelian group C of a family y of elements    *)
(* of an abelian group G. The sum is unchanged by the substitution           *)
(* a -> s a^-1 for s in S; hence, if an endomorphism c of G satisfies        *)
(* c(y a) = - y(s a^-1) + t for all a in S, then c(Z) + Z = #S t for the sum *)
(* Z of the y a, and c(2 Z) = - 2 Z if t has order 2.                        *)
(* ------------------------------------------------------------------------- *)

let TYC_SUM_REFLECT = prove
 (`!(G:A group) (C:B group) (y:B->A) (S:B->bool) (s:B).
        abelian_group G /\ abelian_group C /\ S subgroup_of C /\ s IN S
        ==> group_sum G S (\a. y(group_mul C s (group_inv C a))) =
            group_sum G S y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `C:B group`; `\b:B. (y:B->A)(group_mul C s b)`;
    `S:B->bool`] GROUP_SUM_INV_REINDEX) THEN
  MP_TAC(ISPECL [`subgroup_generated C (S:B->bool)`; `G:A group`; `s:B`;
                 `y:B->A`] GROUP_SUM_LEFT_TRANSLATE) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_SUBGROUP_INV;
               CONJUNCT2 SUBGROUP_GENERATED; SUBGROUP_OF_IMP_SUBSET]);;

let TYC_SUM_CONJ = prove
 (`!(G:A group) (C:B group) (c:A->A) (t:A) (y:B->A) (S:B->bool) (s:B).
        abelian_group G /\ abelian_group C /\ group_homomorphism(G,G) c /\
        t IN group_carrier G /\ S subgroup_of C /\ FINITE S /\ s IN S /\
        (!a. a IN S ==> y a IN group_carrier G) /\
        (!a. a IN S
             ==> c(y a) =
                 group_mul G
                  (group_inv G (y(group_mul C s (group_inv C a)))) t)
        ==> group_mul G (c(group_sum G S y)) (group_sum G S y) =
            group_pow G t (CARD S)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:B. a IN S
          ==> (y:B->A)(group_mul C s (group_inv C a)) IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A->A)(group_sum G S (y:B->A)) =
    group_mul G (group_inv G (group_sum G S y)) (group_pow G t (CARD S))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`G:A group`; `G:A group`; `c:A->A`; `S:B->bool`; `y:B->A`;
      `\a:B. group_inv G ((y:B->A)(group_mul C s (group_inv C a)))`;
      `\a:B. (t:A)`] HYF_SUM_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV; GROUP_SUM_CONST;
      ABELIAN_GROUP_SUM_INV; TYC_SUM_REFLECT];
    ASM_SMT_TAC[GROUP_SUM; GROUP_POW; abelian_group; GROUP_INV;
      GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID]]);;

let TYC_DOUBLE_CONJ = prove
 (`!(G:A group) (c:A->A) (t:A) (x:A) n.
        abelian_group G /\ group_homomorphism(G,G) c /\
        t IN group_carrier G /\ group_element_order G t = 2 /\
        x IN group_carrier G /\
        group_mul G (c x) x = group_pow G t n
        ==> c(group_pow G x 2) = group_inv G (group_pow G x 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G:A group`; `c:A->A`]
    GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
  ASM_SIMP_TAC[GROUP_POW; GSYM ABELIAN_GROUP_MUL_POW] THEN
  SUBGOAL_THEN `group_mul G x ((c:A->A) x) = group_pow G t n`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW_EQ_ID] THEN
  CONV_TAC NUMBER_RULE);;

let TYC_POWERS_SUBGROUP = prove
 (`!(C:A group) n.
        abelian_group C
        ==> {group_pow C c n | c | c IN group_carrier C} subgroup_of C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`C:A group`; `C:A group`; `\c:A. group_pow C c n`]
    SUBGROUP_GROUP_IMAGE) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_image;
               SIMPLE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Congruences.                                                              *)
(* ------------------------------------------------------------------------- *)

let TYC_CONG_7_LT = prove
 (`!N. (N == 7) (mod 8) ==> 1 < N`,
  ASM_SMT_TAC[CONG]);;

let TYC_CONG_MODULUS = prove
 (`!m n x y:num. (x == y) (mod (m * n)) ==> (x == y) (mod m)`,
  CONV_TAC NUMBER_RULE);;

let TYC_CONG_8_4 = prove
 (`!d. (d == 1) (mod 8) ==> (d == 1) (mod 4)`,
  GEN_TAC THEN SUBST1_TAC(ARITH_RULE `8 = 4 * 2`) THEN
  REWRITE_TAC[TYC_CONG_MODULUS]);;

let TYC_CONG_4_ODD = prove
 (`!d. (d == 1) (mod 4) ==> ODD d`,
  MATCH_ACCEPT_TAC PGT_CONG_1_MOD_4_ODD);;

let TYC_CONG_7_3 = prove
 (`!N. (N == 7) (mod 8) ==> (N == 3) (mod 4)`,
  MESON_TAC[HGP_CONG_7_MOD_8]);;

let TYC_CONG_MUL_1 = prove
 (`!e d a n:num. (e * d == a) (mod n) /\ (d == 1) (mod n)
                 ==> (e == a) (mod n)`,
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The group of the curve y^2 = x^3 - x over the complex numbers, the class  *)
(* group of Q(sqrt(-N)), and the points of a family with the Galois          *)
(* property.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TYC_ABELIAN = el 0 (CONJUNCTS IMQ_TYZ_GROUP)
and TYC_ID = el 2 (CONJUNCTS IMQ_TYZ_GROUP)
and TYC_INV = el 3 (CONJUNCTS IMQ_TYZ_GROUP)
and TYC_MUL = el 4 (CONJUNCTS IMQ_TYZ_GROUP);;

let TYC_CLASS_GROUP = prove
 (`!N. squarefree N
       ==> abelian_group(class_group(ring_of_integers(imq_field N))) /\
           FINITE(group_carrier
                   (class_group(ring_of_integers(imq_field N))))`,
  ASM_SMT_TAC[IMQ_FIELD; ABELIAN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS;
    FINITE_CLASS_GROUP]);;

let TYC_POINTS = prove
 (`!y N a.
        heegner_galois y N /\
        a IN group_carrier(class_group(ring_of_integers(imq_field N)))
        ==> y N a IN group_carrier(ec_group(tyz_curve complex_ring))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[heegner_galois; heegner_frobenius; finite_galois_subfields;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[ALGEBRAIC_NUMBERS_SUBFIELD_GENERATED; TYZ_CURVE_GROUP;
    subgroup_of; IN]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation on the genus point and on the trace.                  *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_GENUS_POINT_CONJ = prove
 (`!y t N.
        squarefree N /\ (N == 7) (mod 8) /\
        t IN group_carrier(ec_group(tyz_curve complex_ring)) /\
        group_element_order (ec_group(tyz_curve complex_ring)) t = 2 /\
        heegner_galois y N /\ heegner_conj t y N
        ==> ec_add (tyz_curve complex_ring)
              (ec_map cnj (heegner_genus_point y N))
              (heegner_genus_point y N) =
            group_pow (ec_group(tyz_curve complex_ring)) t
                      (genus_class_number N)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TYC_CLASS_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:(complex->bool)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [heegner_conj]) THEN
  MP_TAC(ISPECL
   [`ec_group(tyz_curve complex_ring)`;
    `class_group(ring_of_integers(imq_field N))`;
    `ec_map cnj`; `t:(complex#complex)option`;
    `(y:num->((complex->bool)->bool)->(complex#complex)option) N`;
    `{group_pow (class_group(ring_of_integers(imq_field N))) c 2 | c |
      c IN group_carrier(class_group(ring_of_integers(imq_field N)))}`;
    `group_pow (class_group(ring_of_integers(imq_field N)))
               (s:(complex->bool)->bool) 2`]
   TYC_SUM_CONJ) THEN
  ASM_SIMP_TAC[TYC_ABELIAN; TYZ_CURVE_CNJ; TYC_POWERS_SUBGROUP; TYC_MUL;
    TYC_INV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE];
      ASM SET_TAC[];
      ASM_SMT_TAC[TYC_POINTS; GROUP_POW];
      ASM_SMT_TAC[GROUP_POW]];
    ALL_TAC] THEN
  ASM_SMT_TAC[heegner_genus_point; GROUP_POW_EQ; CONG_MOD_2_ALT;
    GENUS_CLASS_NUMBER_PARITY; TYC_CONG_7_LT]);;

let HEEGNER_TRACE_CONJ = prove
 (`!y t N.
        squarefree N /\ (N == 7) (mod 8) /\
        t IN group_carrier(ec_group(tyz_curve complex_ring)) /\
        group_element_order (ec_group(tyz_curve complex_ring)) t = 2 /\
        heegner_galois y N /\ heegner_conj t y N
        ==> ec_map cnj
              (group_pow (ec_group(tyz_curve complex_ring))
                         (heegner_trace y N) 2) =
            ec_neg (tyz_curve complex_ring)
              (group_pow (ec_group(tyz_curve complex_ring))
                         (heegner_trace y N) 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TYC_CLASS_GROUP) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:(complex->bool)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [heegner_conj]) THEN
  REWRITE_TAC[GSYM TYC_INV] THEN MATCH_MP_TAC TYC_DOUBLE_CONJ THEN
  MAP_EVERY EXISTS_TAC
   [`t:(complex#complex)option`;
    `CARD(group_carrier(class_group(ring_of_integers(imq_field N))))`] THEN
  ASM_REWRITE_TAC[TYC_ABELIAN; TYZ_CURVE_CNJ; heegner_trace; GROUP_SUM;
                  ETA_AX] THEN
  ASM_SMT_TAC[TYC_SUM_CONJ; TYC_ABELIAN; TYZ_CURVE_CNJ; CARRIER_SUBGROUP_OF;
    GROUP_POW; TYC_MUL; TYC_INV; TYC_POINTS]);;

(* ------------------------------------------------------------------------- *)
(* The genus point and the character sums: 2^(omega(N)-1) times the genus    *)
(* point is, up to torsion, the sum of the character sums over the divisors  *)
(* d = 1 (mod 8) of N.                                                       *)
(* ------------------------------------------------------------------------- *)

let TYC_IMQ_OF_NUM = prove
 (`!N n. ring_of_num (imq_field N) n = Cx(&n)`,
  REWRITE_TAC[HGP_IMQ_OPS]);;

let TYC_PRIME_TWO_CLASS = prove
 (`!N P. squarefree N /\
         prime_ideal (ring_of_integers(imq_field N)) P /\ Cx(&2) IN P
         ==> ideal_class (ring_of_integers(imq_field N)) P IN
             group_carrier(class_group(ring_of_integers(imq_field N)))`,
  ASM_SMT_TAC[IMQ_FIELD; IDEAL_CLASS_IN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS;
    PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS; HGP_IMQ_OPS; CX_INJ]);;

let HEEGNER_CHARACTER_SUMS = prove
 (`!y N. squarefree N /\ (N == 7) (mod 8) /\
        heegner_galois y N /\ heegner_two y N
        ==> ~(group_element_order (ec_group(tyz_curve complex_ring))
               (group_div (ec_group(tyz_curve complex_ring))
                 (group_pow (ec_group(tyz_curve complex_ring))
                   (heegner_genus_point y N)
                   (2 EXP (CARD {p | prime p /\ p divides N} - 1)))
                 (group_sum (ec_group(tyz_curve complex_ring))
                   {d | d divides N /\ (d == 1) (mod 8)}
                   (heegner_character_point y N))) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TYC_CLASS_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `P:complex->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [heegner_two]) THEN
  SUBGOAL_THEN
   `heegner_character_point y N =
    \d. group_sum (ec_group(tyz_curve complex_ring))
          (group_carrier(class_group(ring_of_integers(imq_field N))))
          (\a. group_zpow (ec_group(tyz_curve complex_ring)) (y N a)
                          (genus_character (imq_field N) d a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; heegner_character_point]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(tyz_curve complex_ring)`;
    `class_group(ring_of_integers(imq_field N))`;
    `(y:num->((complex->bool)->bool)->(complex#complex)option) N`;
    `{d | d divides N /\ (d == 1) (mod 4)}`;
    `{d | d divides N /\ (d == 1) (mod 8)}`;
    `genus_character (imq_field N)`;
    `ideal_class (ring_of_integers(imq_field N)) (P:complex->bool)`;
    `2 EXP (CARD {p | prime p /\ p divides N} - 1)`]
   GENUS_POINT_CHARACTER_SUMS) THEN
  REWRITE_TAC[heegner_genus_point] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TYC_ABELIAN; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides N}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SQUAREFREE_IMP_NZ] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[TYC_CONG_8_4];
    MATCH_MP_TAC TYC_PRIME_TWO_CLASS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TYC_POINTS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GENUS_CHARACTER_MUL; TYC_CONG_4_ODD];
    ASM_SMT_TAC[GENUS_CHARACTER_MUL; TYC_CONG_4_ODD];
    ASM_SMT_TAC[GENUS_CHARACTER_PRIME_TWO; TYC_IMQ_OF_NUM];
    ASM_SIMP_TAC[GENUS_CHARACTER_SUM; TYC_CONG_7_3];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[heegner_genus_point]]);;

(* ------------------------------------------------------------------------- *)
(* The induction: the trace has infinite order when the genus sum is odd.    *)
(* ------------------------------------------------------------------------- *)

let TYC_TRACE = prove
 (`!y N. heegner_trace y N IN
         group_carrier(ec_group(tyz_curve complex_ring))`,
  REWRITE_TAC[heegner_trace; GROUP_SUM]);;

let HEEGNER_TRACE_INFINITE_ORDER = prove
 (`!y. heegner_points y /\ heegner_comparison y
      ==> !N. squarefree N /\ (N == 7) (mod 8) /\
              ODD(tyz7_genus_sum genus_class_number N)
              ==> group_element_order (ec_group(tyz_curve complex_ring))
                                      (heegner_trace y N) = 0`,
  GEN_TAC THEN REWRITE_TAC[heegner_points] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:(complex#complex)option` STRIP_ASSUME_TAC)
   ASSUME_TAC) THEN
  MATCH_MP_TAC TYZ7_ABSTRACT_INDUCTION THEN MAP_EVERY EXISTS_TAC [`ec_map cnj`;
    `t:(complex#complex)option`; `heegner_genus_point y`;
    `heegner_character_point y`] THEN
  ASM_REWRITE_TAC[TYC_ABELIAN; TYZ_CURVE_CNJ; TYC_ID] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TYZ_CURVE_TWO_TORSION; ec_map; CNJ_CX; CNJ_NEG];
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `N:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[TYC_TRACE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[heegner_genus_point; GROUP_SUM];
    REWRITE_TAC[heegner_character_point; GROUP_SUM];
    REWRITE_TAC[heegner_character_point; heegner_trace] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; GENUS_CHARACTER_1; IMQ_FIELD; GROUP_ZPOW_1;
      TYC_POINTS];
    ASM_SMT_TAC[TYC_MUL; HEEGNER_GENUS_POINT_CONJ];
    MATCH_MP_TAC HEEGNER_CHARACTER_SUMS THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[divides; DIV_MULT; heegner_comparison;
      TYC_CONG_MUL_1];
    ASM_SMT_TAC[HEEGNER_GENUS_POINTS_SUBGROUP; SQUAREFREE_DIVISOR]]);;

(* ------------------------------------------------------------------------- *)
(* For the criterion (TYZ7_GENUS_CRITERION of Congruent/comparison.ml),      *)
(* where twice the trace is a point over Q(sqrt(-D)) that complex            *)
(* conjugation maps to its negative and whose double is not the point at     *)
(* infinity: the points of E over Q(sqrt(-N)) form a subgroup.               *)
(* ------------------------------------------------------------------------- *)

let TYC_IMQ_SUBGROUP = prove
 (`!N. ec_curve(tyz_curve(imq_field N)) subgroup_of
       ec_group(tyz_curve complex_ring)`,
  REWRITE_TAC[IMQ_FIELD_TYZ_GROUP]);;
