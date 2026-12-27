(* ========================================================================= *)
(* The comparison statement for the Heegner points of level 32 on the curve  *)
(* A: y^2 = x^3 + 4 x and of level 64 on E: y^2 = x^3 - x, and the genus     *)
(* criterion of Tian, Yuan and Zhang for congruent numbers D = 7 (mod 8).    *)
(*                                                                           *)
(* Let d0 = 7 (mod 8) be squarefree and r an integer with r^2 = -d0          *)
(* (mod 128) and r = 3 (mod 4). For d >= 1 and an integer h let              *)
(*                                                                           *)
(*   y(d,h) = heegner_twisted_point d0 r d h                                 *)
(*                                                                           *)
(* (Congruent/heegnersums32.ml) be the sum in the group of A, over the       *)
(* classes modulo Gamma_0(32) of the positive definite forms Q = (a,b,c) of  *)
(* discriminant -d0 d with 32 | a and b = r h (mod 64), of chi(Q) times the  *)
(* point x032_point(z_Q) of the modular parametrization of A by X_0(32) at   *)
(* the root z_Q of Q in the upper half-plane; chi is the genus character of  *)
(* d0 on forms. Let ts(d) = tunnell_sum d be the sum of the signs (-1)^z     *)
(* over the integer solutions of 2 x^2 + y^2 + 8 z^2 = d                     *)
(* (Congruent/tunnell.ml). The theorems:                                     *)
(*                                                                           *)
(*   HEEGNER_TWISTED_POINT_HECKE_3                                           *)
(*     y(9,3) = -y(1,1).                                                     *)
(*   HEEGNER_TWISTED_POINT_COMPARISON                                        *)
(*     for squarefree d0 d1 with d1 = 1 (mod 8), d1 > 1, and h with          *)
(*     h^2 = d1 (mod 128), h = 1 (mod 4): ts(d1) is even, and                *)
(*     y(d1,h) - (ts(d1) / 2) y(1,1) is a point of finite order of A.        *)
(*   HEEGNER_COMPARISON32_X0                                                 *)
(*     the comparison statement for the points heegner_x0 of level 32 on A,  *)
(*     with its two sums written out.                                        *)
(*   HEEGNER_COMPARISON_Y0     |- heegner_comparison heegner_y0              *)
(*   TYZ7_GENUS_CRITERION                                                    *)
(*     |- !D. squarefree D /\ (D == 7) (mod 8) /\                            *)
(*            ODD(tyz7_genus_sum genus_class_number D)                       *)
(*            ==> congruent_number(&D)                                       *)
(*                                                                           *)
(* TYZ7_GENUS_CRITERION is the genus criterion of Tian, Yuan and Zhang for   *)
(* D = 7 (mod 8), as a theorem: a squarefree D = 7 (mod 8) is a congruent    *)
(* number if the sum, over the factorizations D = d0 d1 ... dl with          *)
(* d0 = 7 (mod 8) and an unordered set of factors d1, ..., dl = 1 (mod 8),   *)
(* all greater than 1, of the products g(d0) g(d1) ... g(dl) is odd, where   *)
(* g(d) is the number of squares in the ideal class group of Q(sqrt(-d))     *)
(* (tyz7_genus_sum of Elliptic/tyzgenus7.ml; Y. Tian, X. Yuan and S. Zhang,  *)
(* "Genus periods, genus points and congruent number problem", Asian J.      *)
(* Math. 21 (2017), the criterion of its main theorem on congruent numbers   *)
(* in the case n = 7 (mod 8), the first of the two sums there).              *)
(*                                                                           *)
(* In the two comparison statements heegner_x0 N a and heegner_y0 N a are    *)
(* the Heegner points of level 32 on A and of level 64 on E of the ideal     *)
(* class a of Q(sqrt(-N)) (Congruent/heegnerfamily.ml);                      *)
(* HEEGNER_COMPARISON32_X0 with x = heegner_x0, and heegner_comparison x     *)
(* (Congruent/inputs.ml) with x = heegner_y0, say that for squarefree        *)
(* d0 d1 with d0 = 7, d1 = 1 (mod 8), d1 > 1, there are an odd M and an      *)
(* integer l of the parity of the genus sum tyz1_genus_sum                   *)
(* genus_class_number d1 such that M times the sum of the chi_d1(a) x (d0    *)
(* d1) a over the classes a of Q(sqrt(-d0 d1)), minus 2^omega(d1) l times    *)
(* the sum of the x d0 b over the classes b of Q(sqrt(-d0)), has finite      *)
(* order; chi_d1 is the genus character of d1 and omega(d1) the number of    *)
(* primes of d1. For the Heegner points this is the comparison of Heegner    *)
(* divisors with the coefficients of a modular form of weight 3/2 (Gross,    *)
(* Kohnen and Zagier), here with Tunnell's form.                             *)
(*                                                                           *)
(* The relation at 3. The Hecke operator T_3 annihilates the newform of      *)
(* level 32, so the four points x032_point(3 z), x032_point((z + j) / 3),    *)
(* j = 0, 1, 2, add up to the neutral element of A (X032_HECKE_3 of          *)
(* Congruent/hecke3.ml). For a map on the upper half-plane with this         *)
(* property that is invariant under Gamma_0(32), the twisted sum over the    *)
(* classes of the forms of discriminant -9 d0 with b = 3 r (mod 64) is the   *)
(* negative of the sum over the classes of discriminant -d0 with             *)
(* b = r (mod 64), provided chi = 1 on the latter forms                      *)
(* (HEEGNER_CLASSES_HECKE_3 of Modular/heegner_hecke_sums.ml); and chi = 1   *)
(* there, these forms being in the principal genus                           *)
(* (HEEGNER_FORM_CHARACTER_PRINCIPAL of Congruent/heegnersums32.ml).         *)
(*                                                                           *)
(* The comparison. Write c for complex conjugation of the coordinates, a     *)
(* homomorphism of the group of A, and y' = y - c y. The twisted traces of   *)
(* the completed Weierstrass zeta function over the same classes of forms    *)
(* are the coefficients of a modular form of weight 3/2; its comparison      *)
(* with Tunnell's form gives a relation between the traces, and the theorem  *)
(* of Schneider and Lang on differentials of the third kind turns it into    *)
(* a statement on points (HEEGNER_TWISTED_POINT_TORSION of                   *)
(* Congruent/tracetorsion.ml): there is an integer e such that               *)
(*                                                                           *)
(*   8 y'(d1,h) - (3 ts(d1) + 2 e) y'(1,1) + (ts(d1) - 2 e) y'(9,3)          *)
(*                                                                           *)
(* has finite order. Now y'(9,3) = -y'(1,1) by the relation at 3, so e       *)
(* drops out; c y = -y + k (2,4) with an integer k for y = y(d1,h) and       *)
(* y = y(1,1) (HEEGNER_TWISTED_POINT_CNJ), where (2,4) is a point of order   *)
(* 4 of A, so 4 y' = 8 y; and ts(d1) = 2 a with a = 2^omega(d1) l and l of   *)
(* the parity of the genus sum (TUNNELL_GENUS_PARITY of                      *)
(* Congruent/tunnellparity.ml). Hence the point above is                     *)
(* 16 (y(d1,h) - a y(1,1)) (HCMP_DIVISOR_POINT, a computation in an abelian  *)
(* group), and y(d1,h) - a y(1,1) has finite order                           *)
(* (HCMP_FINITE_ORDER_ZPOW).                                                 *)
(*                                                                           *)
(* The dictionary between forms and ideal classes                            *)
(* (HEEGNER_TWISTED_POINT_CHARACTER, HEEGNER_TWISTED_POINT_TRACE) identifies *)
(* y(d1,h) with the sum of the chi_d1(a) heegner_x0 (d0 d1) a and y(1,1)     *)
(* with the sum of the heegner_x0 d0 b. The numbers r and h exist: an        *)
(* integer n = 1 + 8 x has the square root 1 + 4 x - 8 x^2 modulo 128, as    *)
(* (1 + 4 x - 8 x^2)^2 = n + 64 x^3 (x - 1) (HCMP_SQRT_MOD_128, HCMP_ROOTS). *)
(* This is HEEGNER_COMPARISON32_X0, with M = 1. The statement for the        *)
(* points of level 64 on E follows by the 2-isogeny from E to A              *)
(* (HEEGNER_COMPARISON_Y0, by the lemmas of Congruent/comparison32.ml), and  *)
(* the genus criterion follows from it by the properties of the Heegner      *)
(* points of level 64 under the Galois group, under complex conjugation and  *)
(* at the primes above 2 (HEEGNER_POINTS_Y0 of Congruent/heegnergalois.ml),  *)
(* and the induction of Tian, Yuan and Zhang (HEEGNER_TRACE_INFINITE_ORDER   *)
(* of Congruent/criterion.ml), by which the trace P(D) of the points         *)
(* heegner_y0 D a over the classes a has infinite order when the sum of the  *)
(* criterion for D is odd. The last step is the proof of                     *)
(* TYZ7_GENUS_CRITERION: P(D) is rational over Q(sqrt(-D))                   *)
(* (HEEGNER_TRACE_RATIONAL of Congruent/galois.ml) and complex conjugation   *)
(* maps 2 P(D) to - 2 P(D) (HEEGNER_TRACE_CONJ of Congruent/criterion.ml),   *)
(* so that 2 P(D) = (r, s sqrt(-D)) with rational r and s, and s is not 0    *)
(* when P(D) has infinite order; then (- D r, D^2 s) is a rational point of  *)
(* y^2 = x^3 - D^2 x with nonzero second coordinate, and D is a congruent    *)
(* number (IMQ_POINT_CONGRUENT of Congruent/imqfield.ml).                    *)
(*                                                                           *)
(* Lemmas of general use: HCMP_FINITE_ORDER_ZPOW (an element of a group      *)
(* with a nonzero power of finite order has finite order), HCMP_DIV_INV,     *)
(* HCMP_DIV_REFLECT (abelian groups), HCMP_SQRT_MOD_128.                     *)
(*                                                                           *)
(* Sources: Y. Tian, X. Yuan and S. Zhang, "Genus periods, genus points and  *)
(* congruent number problem", Asian J. Math. 21 (2017) (the criterion and    *)
(* the induction on the number of prime factors); B. Gross, W. Kohnen and    *)
(* D. Zagier, "Heegner points and derivatives of L-series. II", Math. Ann.   *)
(* 278 (1987) (the Heegner divisors as coefficients of a form of weight      *)
(* 3/2); J. H. Bruinier and K. Ono, "Heegner divisors, L-functions and       *)
(* harmonic weak Maass forms", Ann. of Math. 172 (2010) (the proof by        *)
(* twisted traces and differentials of the third kind); C. Alfes,            *)
(* M. Griffin, K. Ono and L. Rolen, "Weierstrass mock modular forms and      *)
(* elliptic curves" (the completed zeta function on X_0(32) and its          *)
(* traces); J. B. Tunnell, "A classical Diophantine problem and modular      *)
(* forms of weight 3/2", Invent. Math. 72 (1983); B. Gross, "Heegner points  *)
(* on X_0(N)", in: Modular forms, Ellis Horwood 1984.                        *)
(* ========================================================================= *)

needs "Congruent/tracetorsion.ml";;
needs "Congruent/hecke3.ml";;
needs "Modular/heegner_hecke_sums.ml";;
needs "Congruent/comparison32.ml";;
needs "Congruent/tunnellparity.ml";;
needs "Congruent/heegnergalois.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Square roots modulo 128. An integer n = 1 + 8 x has the square root       *)
(* 1 + 4 x - 8 x^2, which is 1 modulo 4: its square is n + 64 x^3 (x - 1),   *)
(* and x (x - 1) is even. Hence the residues r and h of the statements       *)
(* below exist for every d0 = 7 and d1 = 1 modulo 8.                         *)
(* ------------------------------------------------------------------------- *)

let HCMP_SQRT_MOD_128 = prove
 (`!n:int. (n == &1) (mod &8)
           ==> ?h. (h pow 2 == n) (mod &128) /\ (h == &1) (mod &4)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  EXISTS_TAC `(&1 + &4 * x) - &8 * (x:int) pow 2` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE] THEN
  SUBGOAL_THEN `?m:int. x * (x - &1) = &2 * m` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[int_divides; INT_2_DIVIDES_MUL; INT_2_DIVIDES_SUB;
     INT_REM_2_DIVIDES];
    ALL_TAC] THEN
  REWRITE_TAC[int_congruent] THEN EXISTS_TAC `x pow 2 * m:int` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH
   `n - &1:int = &8 * x ==> n = &1 + &8 * x`)) THEN
  DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let HCMP_CONG_7_MOD_8 = prove
 (`!x:int. (x == &7) (mod &8)
           ==> (--x == &1) (mod &8) /\ (x == &3) (mod &4)`,
  GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN CONJ_TAC THENL
   [EXISTS_TAC `--q - &1:int`; EXISTS_TAC `&2 * q + &1:int`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let HCMP_ROOTS = prove
 (`!d0 d1. (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8)
           ==> ?(r:int) (h:int).
                  (r pow 2 == -- &d0) (mod &128) /\
                  (r == -- &1) (mod &4) /\
                  (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)`,
  REWRITE_TAC[num_congruent] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `&d1:int` HCMP_SQRT_MOD_128) THEN
  MP_TAC(SPEC `-- &d0:int` HCMP_SQRT_MOD_128) THEN
  ASM_SIMP_TAC[HCMP_CONG_7_MOD_8] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`--s:int`; `h:int`] THEN
  ASM_REWRITE_TAC[INT_POW_NEG; ARITH] THEN
  UNDISCH_TAC `(s:int == &1) (mod &4)` THEN
  SPEC_TAC(`&4:int`,`n:int`) THEN SPEC_TAC(`&1:int`,`a:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Groups. An element with a nonzero power of finite order has finite order. *)
(* ------------------------------------------------------------------------- *)

let HCMP_FINITE_ORDER_ZPOW = prove
 (`!(G:A group) x n.
        x IN group_carrier G /\ ~(n = &0) /\
        ~(group_element_order G (group_zpow G x n) = 0)
        ==> ~(group_element_order G x = 0)`,
  ASM_SMT_TAC[GROUP_POW_ELEMENT_ORDER; GROUP_ZPOW; GROUP_NPOW; GROUP_ZPOW_MUL;
    GROUP_ZPOW_EQ_ID; INT_DIVIDES_ZERO; INT_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* Abelian groups, written additively in these comments. If u is killed by   *)
(* 4, then 4 n (x - (-x + u)) = 8 n x. For an endomorphism c,                *)
(* -x - c(-x) = -(x - c x). And the computation of the comparison: if        *)
(* c p = -p + k t and c q = -q + j t with 4 t = 0, and s = 2 a, then         *)
(* 8 (p - c p) - (3 s + 2 e) (q - c q) + (s - 2 e) (-q - c(-q)) =            *)
(* 16 (p - a q) for every e.                                                 *)
(* ------------------------------------------------------------------------- *)

let HCMP_DIV_REFLECT = prove
 (`!(G:A group) x u n.
        abelian_group G /\ x IN group_carrier G /\ u IN group_carrier G /\
        group_zpow G u (&4) = group_id G
        ==> group_zpow G (group_div G x (group_mul G (group_inv G x) u))
                       (&4 * n) =
            group_zpow G x (&8 * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_div G x (group_mul G (group_inv G x) u):A =
    group_mul G (group_zpow G x (&2)) (group_inv G u)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_2; group_div; GROUP_INV_MUL; GROUP_INV;
     GROUP_INV_INV; ABELIAN_GROUP_MUL_AC];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_ZPOW_MUL; GROUP_INV; GROUP_INV_ZPOW; GROUP_INV_ID;
    GROUP_ZPOW_ID; ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_MUL_RID]);;

let HCMP_DIV_INV = prove
 (`!(G:A group) (c:A->A) x.
        abelian_group G /\ group_homomorphism(G,G) c /\ x IN group_carrier G
        ==> group_div G (group_inv G x) (c(group_inv G x)) =
            group_inv G (group_div G x (c x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV; ABELIAN_GROUP_MUL_AC; group_div;
    GROUP_INV_MUL; GROUP_INV]);;

let HCMP_DIVISOR_POINT = prove
 (`!(G:A group) (c:A->A) p q t k j s e a.
        abelian_group G /\ group_homomorphism(G,G) c /\
        p IN group_carrier G /\ q IN group_carrier G /\
        t IN group_carrier G /\ group_zpow G t (&4) = group_id G /\
        c p = group_mul G (group_inv G p) (group_zpow G t k) /\
        c q = group_mul G (group_inv G q) (group_zpow G t j) /\
        s = &2 * a
        ==> group_mul G
              (group_zpow G (group_div G p (c p)) (&8))
              (group_mul G
                (group_zpow G (group_div G q (c q)) (--(&3 * s + &2 * e)))
                (group_zpow G
                  (group_div G (group_inv G q) (c(group_inv G q)))
                  (s - &2 * e))) =
            group_zpow G (group_div G p (group_zpow G q a)) (&16)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HCMP_DIV_INV] THEN
  SUBGOAL_THEN
   `!i. group_zpow G (group_zpow G (t:A) i) (&4) = group_id G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `q':A = group_div G q (group_mul G (group_inv G q) (group_zpow G t j))` THEN
  SUBGOAL_THEN `(q':A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "q'" THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_INV; GROUP_ZPOW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_INV; GSYM GROUP_ZPOW_ADD;
    INT_ARITH `--(&3 * s + &2 * e) + --(s - &2 * e):int = &4 * --s`] THEN
  EXPAND_TAC "q'" THEN
  SUBST1_TAC(INT_ARITH `&8:int = &4 * &2`) THEN
  ASM_SIMP_TAC[HCMP_DIV_REFLECT; GROUP_ZPOW; ABELIAN_GROUP_DIV_ZPOW; group_div;
    GSYM GROUP_ZPOW_NEG; GSYM GROUP_ZPOW_MUL] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The relation at 3 for the twisted sums of points: y(9,3) = -y(1,1).       *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWISTED_POINT_HECKE_3 = prove
 (`!d0 r.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4)
        ==> heegner_twisted_point d0 r 9 (&3) =
            ec_neg curve_a32 (heegner_twisted_point d0 r 1 (&1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heegner_twisted_point;
    INT_ARITH `--(&d0 * &9):int = -- &9 * &d0`;
    INT_ARITH `r * &3:int = &3 * r`; INT_MUL_RID] THEN
  MP_TAC(ISPECL
   [`ec_group curve_a32`; `32`; `d0:num`; `r:int`; `x032_point`]
   HEEGNER_CLASSES_HECKE_3) THEN
  REWRITE_TAC[MODPARAM_A32_OPERATIONS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 CURVE_A32_GROUP; X032_POINT_INVARIANT;
               X032_HECKE_3] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC DIVIDES_CONV;
    CONV_TAC COPRIME_CONV;
    UNDISCH_TAC `(d0 == 7) (mod 8)` THEN
    SIMP_TAC[num_congruent; HCMP_CONG_7_MOD_8];
    ASM_SMT_TAC[X064_PSI_CURVE; CURVE_A32_GROUP; IN];
    ASM_SMT_TAC[HEEGNER_FORM_CHARACTER_PRINCIPAL]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of y(d1,h) with y(1,1): the point of the divisor of        *)
(* HEEGNER_TWISTED_POINT_TORSION is 16 (y(d1,h) - (ts(d1) / 2) y(1,1)).      *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_TWISTED_POINT_COMPARISON = prove
 (`!d0 d1 r h.
        squarefree(d0 * d1) /\ (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\
        1 < d1 /\
        (r pow 2 == -- &d0) (mod &128) /\ (r == -- &1) (mod &4) /\
        (h pow 2 == &d1) (mod &128) /\ (h == &1) (mod &4)
        ==> ?a. tunnell_sum d1 = &2 * a /\
                ~(group_element_order (ec_group curve_a32)
                   (group_div (ec_group curve_a32)
                     (heegner_twisted_point d0 r d1 h)
                     (group_zpow (ec_group curve_a32)
                       (heegner_twisted_point d0 r 1 (&1)) a)) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `squarefree d0 /\ squarefree d1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_MUL]; ALL_TAC] THEN
  MP_TAC(SPEC `d1:num` TUNNELL_GENUS_PARITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `&2 pow CARD {p | prime p /\ p divides d1} * l:int` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a:int = &2 pow CARD {p | prime p /\ p divides d1} * l` THEN
  MP_TAC(SPEC_ALL HEEGNER_TWISTED_POINT_TORSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST_ALL_TAC] THEN
    UNDISCH_TAC `squarefree 9` THEN REWRITE_TAC[squarefree] THEN
    DISCH_THEN(MP_TAC o SPEC `3`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` MP_TAC) THEN
  ASM_SIMP_TAC[HEEGNER_TWISTED_POINT_HECKE_3] THEN
  MP_TAC(SPEC_ALL HEEGNER_TWISTED_POINT_CNJ) THEN
  MP_TAC(SPECL [`d0:num`; `1`; `r:int`; `&1:int`]
    HEEGNER_TWISTED_POINT_CNJ) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; CONG_REFL; INT_POW_ONE; INT_CONG_REFL;
    GSYM(CONJUNCT2 MODPARAM_A32_OPERATIONS)] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  MP_TAC(ISPECL
   [`ec_group curve_a32`;
    `ec_map cnj:(complex#complex)option->(complex#complex)option`;
    `heegner_twisted_point d0 r d1 h`;
    `heegner_twisted_point d0 r 1 (&1)`;
    `SOME(Cx(&2),Cx(&4))`; `k:int`; `j:int`; `tunnell_sum d1`; `e:int`;
    `a:int`] HCMP_DIVISOR_POINT) THEN
  ASM_SMT_TAC[CURVE_A32_GROUP; CURVE_A32_CNJ; CURVE_A32_TORSION;
    heegner_twisted_point; GROUP_SUM; GROUP_ZPOW_EQ_ID; INT_DIVIDES_REFL;
    HCMP_FINITE_ORDER_ZPOW; GROUP_DIV; GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* The comparison statement for the Heegner points of level 32 (with M = 1)  *)
(* and for those of level 64, and the genus criterion of Tian, Yuan and      *)
(* Zhang for D = 7 (mod 8).                                                  *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_COMPARISON32_X0 = prove
 (`!d0 d1. squarefree(d0 * d1) /\
           (d0 == 7) (mod 8) /\ (d1 == 1) (mod 8) /\ 1 < d1
           ==> ?M l. ODD M /\
                     (l == &(tyz1_genus_sum genus_class_number d1))
                     (mod &2) /\
                     ~(group_element_order (ec_group curve_a32)
                         (group_div (ec_group curve_a32)
                           (group_pow (ec_group curve_a32)
                             (group_sum (ec_group curve_a32)
                               (group_carrier
                                 (class_group
                                   (ring_of_integers
                                     (imq_field (d0 * d1)))))
                               (\a. group_zpow (ec_group curve_a32)
                                      (heegner_x0 (d0 * d1) a)
                                      (genus_character
                                        (imq_field (d0 * d1)) d1 a)))
                             M)
                           (group_zpow (ec_group curve_a32)
                             (group_sum (ec_group curve_a32)
                               (group_carrier
                                 (class_group
                                   (ring_of_integers(imq_field d0))))
                               (heegner_x0 d0))
                             (&(2 EXP CARD {p | prime p /\
                                                p divides d1}) * l))) =
                       0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCMP_ROOTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `h:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL HEEGNER_TWISTED_POINT_COMPARISON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `squarefree d0 /\ squarefree d1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SQUAREFREE_MUL]; ALL_TAC] THEN
  MP_TAC(SPEC `d1:num` TUNNELL_GENUS_PARITY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`1`; `l:int`] THEN
  ASM_SMT_TAC[GROUP_POW_1; GROUP_SUM; INT_OF_NUM_POW;
    HEEGNER_TWISTED_POINT_CHARACTER; HEEGNER_TWISTED_POINT_TRACE]);;

let HEEGNER_COMPARISON_Y0 = prove
 (`heegner_comparison heegner_y0`,
  MP_TAC HEEGNER_COMPARISON32_X0 THEN
  REWRITE_TAC[heegner_comparison] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d0:num`; `d1:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `squarefree d0 /\ (d0 * d1 == 7) (mod 8) /\ d1 divides d0 * d1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQUAREFREE_DIVISOR THEN EXISTS_TAC `(d0:num) * d1` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC(NUMBER_RULE
       `!a b c n:num. (a == c) (mod n) /\ (b == 1) (mod n)
                      ==> (a * b == c) (mod n)`) THEN
      ASM_REWRITE_TAC[];
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `heegner_character_point heegner_y0 (d0 * d1) d1 IN
    group_carrier(ec_group(tyz_curve complex_ring)) /\
    heegner_trace heegner_y0 d0 IN
    group_carrier(ec_group(tyz_curve complex_ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[heegner_character_point; heegner_trace; GROUP_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC HC32_TORSION_PREIMAGE THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_POW; GROUP_ZPOW;
               MATCH_MP GROUP_HOMOMORPHISM_DIV (CONJUNCT1 CURVE_A32_ISOGENY);
               MATCH_MP GROUP_HOMOMORPHISM_POW (CONJUNCT1 CURVE_A32_ISOGENY);
               MATCH_MP GROUP_HOMOMORPHISM_ZPOW
                 (CONJUNCT1 CURVE_A32_ISOGENY)] THEN
  ASM_SMT_TAC[HEEGNER_CHARACTER_POINT_ISOGENY; HEEGNER_TRACE_ISOGENY;
    HC32_DIV_POW; CURVE_A32_GROUP; GROUP_SUM; HC32_FINITE_ORDER_POW; GROUP_DIV;
    GROUP_POW; GROUP_ZPOW]);;

let TYZ7_GENUS_CRITERION = prove
 (`!D. squarefree D /\ (D == 7) (mod 8) /\
       ODD(tyz7_genus_sum genus_class_number D)
       ==> congruent_number(&D)`,
  MP_TAC(CONJ HEEGNER_POINTS_Y0 HEEGNER_COMPARISON_Y0) THEN
  SPEC_TAC(`heegner_y0`,
           `y:num->((complex->bool)->bool)->(complex#complex)option`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `D:num` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HEEGNER_TRACE_INFINITE_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `D:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:(complex#complex)option`
    STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [heegner_points]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `D:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MATCH_MP_TAC IMQ_POINT_CONGRUENT THEN
  ASM_SMT_TAC[IN_SUBGROUP_POW; TYC_IMQ_SUBGROUP; IN; HEEGNER_TRACE_RATIONAL;
    HEEGNER_TRACE_CONJ; TYC_ID; GROUP_POW_POW; GROUP_POW_EQ_ID; TYC_TRACE;
    DIVIDES_ZERO]);;
