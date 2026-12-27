(* ========================================================================= *)
(* The theta kernel of level 32 along the modular group: the weight on the   *)
(* isotropic forms, its period and its mean value, and the decay of the      *)
(* kernel and of its coefficient sums towards every cusp.                    *)
(*                                                                           *)
(* A form a X^2 + b X Y + c Y^2 with integer coefficients is the triple      *)
(* q = (a,b,c), with the discriminant D = b^2 - 4 a c, as in                 *)
(* Modular/ternary_theta.ml; z and w are points of the upper half-plane.     *)
(* For a matrix g of the modular group, q o g = form_subst g q and           *)
(* g z = fractional_linear g z. The weight km_weight d0 r h and the kernel   *)
(* theta_km d0 r h w z are those of Congruent/kmkernel.ml; km_coeff W D t z  *)
(* and sg_coeff W D t z are the sums over the forms of discriminant D of     *)
(* Modular/ternary_theta.ml, and (c / d) is the Jacobi symbol. Let d0 be odd *)
(* and squarefree.                                                           *)
(*                                                                           *)
(* The weight on the isotropic forms (0,b,c) = Y (b X + c Y).                *)
(*   KM_WEIGHT_DEGENERATE: km_weight d0 r h (0,b,c) = (c / d0) if d0 | b and *)
(*     b = r h (mod 64), and 0 otherwise.                                    *)
(*   KM_WEIGHT_SUBST_PERIODIC: for every g in the modular group the weight   *)
(*     of (0,b,c) o g has the period 64 d0 in c.                             *)
(*   KM_WEIGHT_MEAN: for d0 not 1 and every g in the modular group the sum   *)
(*     of the weights of the forms (0,b,j) o g over j = 0, ..., 64 d0 - 1    *)
(*     is 0.                                                                 *)
(*                                                                           *)
(* The cusps. Every cusp is the image g(oo) of the cusp at infinity under a  *)
(* matrix g of the modular group, and z |-> g z maps the half-plane          *)
(* Im z >= 1 / 2 onto a neighbourhood of it. Let d0 be not 1.                *)
(*   KM_CUSP: for 0 < v1 <= v2 there are C and e > 0 with                    *)
(*       |theta_km d0 r h w (g z)| <= C exp(-e (Im z)^2)                     *)
(*     for all h, all g in the modular group, v1 <= Im w <= v2 and           *)
(*     Im z >= 1 / 2.                                                        *)
(*   KM_COEFF_CUSP_ROUTE: for an integer D and 0 < t1 <= t2 there are C and  *)
(*     e > 0 such that, with W = km_weight d0 r h, the three numbers         *)
(*     km_coeff W D t (g z), sg_coeff W D t (g z) and the Wirtinger          *)
(*     derivative d/dz of z |-> sg_coeff W D t (g z) at z are bounded in     *)
(*     absolute value by C exp(-e (Im z)^2), for all h, all g in the modular *)
(*     group, t1 <= t <= t2 and Im z >= 1 / 2.                               *)
(* The constants do not depend on h and g: the bounds hold along all cusps   *)
(* at once.                                                                  *)
(*                                                                           *)
(* General lemmas.                                                           *)
(*   KMC_VSUM_CHINESE: for coprime m, n > 0 the sum over j = 0, ..., m n - 1 *)
(*     of h (j mod m) (j mod n) is the double sum of h u v over u < m and    *)
(*     v < n (the Chinese remainder theorem); KMC_VSUM_COPRIME_PERIODS: so   *)
(*     the sum of f(j) g(j) over a full period m n of two complex functions  *)
(*     with the coprime periods m and n is the product of the sums of f and  *)
(*     of g over their periods.                                              *)
(*   KMC_JACOBI_MEAN: for d odd, squarefree and not 1 the sum of the Jacobi  *)
(*     symbols (x / d) over x = 0, ..., d - 1 is 0 (KMC_JACOBI_PRIME_MEAN:   *)
(*     the case of an odd prime).                                            *)
(*   KMC_WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN: two functions that agree on an  *)
(*     open set have the same Wirtinger derivative d/dz at its points.       *)
(*                                                                           *)
(* The proofs. Let g be the matrix with the rows (p,q) and (u,v). The form   *)
(* (0,b,c) o g has the first coefficient u (b p + c u) and the middle        *)
(* coefficient b (p v + q u) + 2 c u v, and its genus character is that of   *)
(* (0,b,c) (FORM_GENUS_CHARACTER_FORM_SUBST), which is (c / d0) if d0 | b    *)
(* and 0 otherwise (FORM_GENUS_CHARACTER_DEGENERATE). So the weight of       *)
(* (0,b,c) o g is (c / d0) if 32 | u (b p + c u),                            *)
(* b (p v + q u) + 2 c u v = r h (mod 64) and d0 | b, and 0 otherwise        *)
(* (KMC_WEIGHT_SUBST_DEGENERATE). The two congruences depend on c modulo 64  *)
(* only and the symbol on c modulo d0: this is the period 64 d0. The weight  *)
(* is the product of a function of the period 64 and of the symbol, of the   *)
(* period d0, and 64 and d0 are coprime; so its sum over a full period       *)
(* 64 d0 is a multiple of the sum of the symbols (x / d0) over a full period *)
(* d0, which is 0 for d0 not 1: if p is a prime factor of d0 = p e, then p   *)
(* is odd and prime to e, (x / d0) = (x / p) (x / e), the sum over a period  *)
(* p e is the product of the sums of (x / p) and of (x / e), and the sum of  *)
(* (x / p) over the residues modulo p is 0 (JACOBI_SUM_RESIDUES). For        *)
(* d0 = 1 the symbol is 1 and the mean value is not 0 in general.            *)
(*                                                                           *)
(* The sum of a weight W at the point g z is the sum of the weight           *)
(* q |-> W(q o g^-1) at the point z (THETA_KM_GEN_SUBST_INV,                 *)
(* KM_COEFF_SUBST_INV, SG_COEFF_SUBST_INV). For W = km_weight d0 r h this    *)
(* weight is bounded by 1 (KM_WEIGHT_BOUND), has the period 64 d0 in c on    *)
(* the forms (0,b,c) and, for d0 not 1, the mean value 0 there. The bounds   *)
(* of Modular/ternary_theta_cusp.ml for such weights (THETA_KM_GEN_CUSP with *)
(* the scale 128 d0, KM_COEFF_CUSP, SG_COEFF_CUSP), whose constants depend   *)
(* on the period and not on the weight, give the two theorems; the Gaussian  *)
(* sums sg_coeff need the mean value 0, and with it d0 not 1; the sums with  *)
(* the function of Kudla and Millson (theta_km and km_coeff) do not. On the  *)
(* upper half-plane, which is open, the function z |-> sg_coeff W D t (g z)  *)
(* is the function sg_coeff (W o g^-1) D t, so the two have the same         *)
(* derivative d/dz.                                                          *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, Traces of CM values of modular      *)
(* functions (Journal fuer die reine und angewandte Mathematik 594, 2006),   *)
(* section 4, and J. Funke, Heegner divisors and nonholomorphic modular      *)
(* forms (Compositio Mathematica 133, 2002), for the decay of the theta      *)
(* kernel of Kudla and Millson at the cusps; C. Alfes and S. Ehlen, Twisted  *)
(* traces of CM values of weak Maass forms (Journal of Number Theory 133,    *)
(* 2013), for the kernel twisted by a genus character; B. H. Gross,          *)
(* W. Kohnen and D. Zagier, Heegner points and derivatives of L-series. II   *)
(* (Mathematische Annalen 278, 1987), section I.2, for the genus character;  *)
(* K. Ireland and M. Rosen, A Classical Introduction to Modern Number        *)
(* Theory, chapters 3 and 5, for the Chinese remainder theorem and the       *)
(* Jacobi symbol.                                                            *)
(* ========================================================================= *)

needs "Congruent/kmkernel.ml";;
needs "Modular/ternary_theta_cusp.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The weight on the isotropic forms (0,b,c), and on the forms (0,b,c) o g   *)
(* for g in the modular group: the genus character is invariant under g, and *)
(* on (0,b,c) it is the symbol (c / d0) if d0 | b and 0 otherwise.           *)
(* ------------------------------------------------------------------------- *)

let KM_WEIGHT_DEGENERATE = prove
 (`!d0 r h b c.
        ODD d0 /\ squarefree d0
        ==> km_weight d0 r h (&0,b,c) =
            if (&d0:int) divides b /\ (b == r * h) (mod &64)
            then int_jacobi(c,&d0) else &0`,
  ASM_SMT_TAC[km_weight; FORM_GENUS_CHARACTER_DEGENERATE; INT_DIVIDES_0]);;

let KMC_WEIGHT_SUBST_DEGENERATE = prove
 (`!d0 r h g b c.
        ODD d0 /\ squarefree d0 /\ g IN group_carrier modular_group
        ==> km_weight d0 r h (form_subst g (&0,b,c)) =
            if (&32:int) divides (b * g$1$1 * g$2$1 + c * g$2$1 pow 2) /\
               (b * (g$1$1 * g$2$2 + g$1$2 * g$2$1) +
                &2 * c * g$2$1 * g$2$2 == r * h) (mod &64) /\
               (&d0:int) divides b
            then int_jacobi(c,&d0) else &0`,
  ASM_SMT_TAC[FORM_GENUS_CHARACTER_FORM_SUBST; FORM_GENUS_CHARACTER_DEGENERATE;
    form_subst; km_weight]);;

(* ------------------------------------------------------------------------- *)
(* The period 64 d0 in c: the two congruences on the coefficients of         *)
(* (0,b,c) o g depend on c modulo 64 only, the symbol on c modulo d0.        *)
(* ------------------------------------------------------------------------- *)

let KM_WEIGHT_SUBST_PERIODIC = prove
 (`!d0 r h g b c.
        ODD d0 /\ squarefree d0 /\ g IN group_carrier modular_group
        ==> km_weight d0 r h (form_subst g (&0,b,c + &(64 * d0))) =
            km_weight d0 r h (form_subst g (&0,b,c))`,
  let lemma1 = prove
   (`!d x c w:int.
        (&32:int) divides (x + (c + &64 * d) * w) <=>
        (&32:int) divides (x + c * w)`,
    MP_TAC(SPECL [`&32:int`; `&2:int`] (INTEGER_RULE
     `!n k d x c w:int.
        n divides (x + (c + (n * k) * d) * w) <=> n divides (x + c * w)`)) THEN
    CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN REWRITE_TAC[])
  and lemma2 = INTEGER_RULE
   `!n d x y c w v:int.
        (x + &2 * (c + n * d) * w * v == y) (mod n) <=>
        (x + &2 * c * w * v == y) (mod n)` in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KMC_WEIGHT_SUBST_DEGENERATE;
    GSYM INT_OF_NUM_MUL; lemma1; lemma2] THEN
  SUBGOAL_THEN
   `int_jacobi(c + &64 * &d0,&d0) = int_jacobi(c,&d0)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for sums: for coprime m, n > 0 the map      *)
(* j |-> (j mod m, j mod n) is a bijection of 0..m n - 1 onto the pairs      *)
(* (u,v) with u < m and v < n. So the sum over a full period of a product of *)
(* two functions with coprime periods is the product of their sums.          *)
(* ------------------------------------------------------------------------- *)

let KMC_VSUM_CHINESE = prove
 (`!m n (h:num->num->real^N).
        coprime(m,n) /\ ~(m = 0) /\ ~(n = 0)
        ==> vsum (0..m * n - 1) (\j. h (j MOD m) (j MOD n)) =
            vsum (0..m - 1) (\u. vsum (0..n - 1) (\v. h u v))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum ((0..m - 1) CROSS (0..n - 1))
         (\p. (h:num->num->real^N) (FST p) (SND p))` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[VSUM_CROSS; FINITE_NUMSEG]] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL THEN
  EXISTS_TAC `\j. (j MOD m,j MOD n)` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `u:num`; `v:num`]
      CHINESE_REMAINDER_UNIQUE) THEN
    ASM_SMT_TAC[CONG_MOD_LT];
    ASM_REWRITE_TAC[ARITH_RULE `a <= m - 1 <=> a < m \/ m = 0 /\ a = 0`;
      MOD_LT_EQ]]);;

let KMC_VSUM_COPRIME_PERIODS = prove
 (`!m n (f:num->complex) (g:num->complex).
        coprime(m,n) /\ ~(m = 0) /\ ~(n = 0) /\
        (!x y. (x == y) (mod m) ==> f x = f y) /\
        (!x y. (x == y) (mod n) ==> g x = g y)
        ==> vsum (0..m * n - 1) (\j. f j * g j) =
            vsum (0..m - 1) f * vsum (0..n - 1) g`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..m * n - 1)
         (\j. (f:num->complex)(j MOD m) * (g:num->complex)(j MOD n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN REWRITE_TAC[CONG_MOD];
    ASM_SIMP_TAC[KMC_VSUM_CHINESE; VSUM_COMPLEX_LMUL; FINITE_NUMSEG;
      VSUM_COMPLEX_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The mean value of the Jacobi symbol modulo an odd squarefree d other than *)
(* 1: for a prime p that divides d = p e the symbol modulo d is the product  *)
(* of the symbols modulo p and modulo e, p and e are coprime, and the sum of *)
(* the symbols modulo the odd prime p over a full period is 0.               *)
(* ------------------------------------------------------------------------- *)

let KMC_JACOBI_PRIME_MEAN = prove
 (`!p. prime p /\ ~(p = 2)
       ==> vsum (0..p - 1) (\x. Cx(real_of_int(int_jacobi(&x,&p)))) =
           Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_REWRITE_TAC[INT_JACOBI_NUMS; VSUM_CX; GSYM int_isum] THEN
  ASM_SMT_TAC[JACOBI_SUM_RESIDUES; NUMSEG_LT]);;

let KMC_JACOBI_MEAN = prove
 (`!d. ODD d /\ squarefree d /\ ~(d = 1)
       ==> vsum (0..d - 1) (\x. Cx(real_of_int(int_jacobi(&x,&d)))) =
           Cx(&0)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_FACTOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ODD_MULT; SQUAREFREE_MUL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 2) /\ ~(e = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_JACOBI_RMUL; int_mul_th; CX_MUL] THEN
  MP_TAC(ISPECL
   [`p:num`; `e:num`;
    `\x:num. Cx(real_of_int(int_jacobi(&x,&p)))`;
    `\x:num. Cx(real_of_int(int_jacobi(&x,&e)))`]
   KMC_VSUM_COPRIME_PERIODS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[num_congruent] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP INT_JACOBI_CONG) THEN REFL_TAC;
    ASM_SIMP_TAC[KMC_JACOBI_PRIME_MEAN; COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The mean value of the weight on the forms (0,b,c) o g: the weight is the  *)
(* product of a function of c of the period 64 (the two congruences and the  *)
(* condition d0 | b) and of the symbol (c / d0), of the period d0.           *)
(* ------------------------------------------------------------------------- *)

let KM_WEIGHT_MEAN = prove
 (`!d0 r h g b.
        ODD d0 /\ squarefree d0 /\ ~(d0 = 1) /\
        g IN group_carrier modular_group
        ==> vsum (0..64 * d0 - 1)
                 (\j. Cx(real_of_int
                          (km_weight d0 r h (form_subst g (&0,b,&j))))) =
            Cx(&0)`,
  let lemma1 = prove
   (`!x y u w:int.
        (x == y) (mod &64)
        ==> ((&32:int) divides (u + x * w) <=>
             (&32:int) divides (u + y * w))`,
    MP_TAC(SPECL [`&32:int`; `&2:int`] (INTEGER_RULE
     `!n k x y u w:int.
        (x == y) (mod (n * k))
        ==> (n divides (u + x * w) <=> n divides (u + y * w))`)) THEN
    CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN REWRITE_TAC[])
  and lemma2 = INTEGER_RULE
   `!n x y u v w z:int.
        (x == y) (mod n)
        ==> ((u + &2 * x * v * w == z) (mod n) <=>
             (u + &2 * y * v * w == z) (mod n))` in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KMC_WEIGHT_SUBST_DEGENERATE] THEN
  MP_TAC(ISPECL
   [`64`; `d0:num`;
    `\j:num. if (&32:int) divides
                (b * (g:int^2^2)$1$1 * g$2$1 + &j * g$2$1 pow 2) /\
                (b * (g$1$1 * g$2$2 + g$1$2 * g$2$1) +
                 &2 * &j * g$2$1 * g$2$2 == r * h) (mod &64) /\
                (&d0:int) divides b
             then Cx(&1) else Cx(&0)`;
    `\j:num. Cx(real_of_int(int_jacobi(&j,&d0)))`]
   KMC_VSUM_COPRIME_PERIODS) THEN
  ASM_SIMP_TAC[KMC_JACOBI_MEAN; COMPLEX_MUL_RZERO] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `64 = 2 EXP 6`; COPRIME_LEXP; COPRIME_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN REWRITE_TAC[num_congruent] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP lemma1 th; MATCH_MP lemma2 th]);
      ASM_SMT_TAC[num_congruent; INT_JACOBI_CONG]];
    ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Wirtinger derivative d/dz is local.                                   *)
(* ------------------------------------------------------------------------- *)

let KMC_WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN = prove
 (`!f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> wirtinger_dz f z = wirtinger_dz g z`,
  ASM_SMT_TAC[WIRTINGER_DZ_FRECHET;
    FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* The kernel along the modular group: the kernel at g z is the kernel at z  *)
(* with the weight q |-> km_weight d0 r h (q o g^-1), which is bounded by 1  *)
(* and has the period 64 d0 in c on the forms (0,b,c).                       *)
(* ------------------------------------------------------------------------- *)

let KM_CUSP = prove
 (`!d0 r v1 v2.
        ODD d0 /\ squarefree d0 /\ ~(d0 = 1) /\ &0 < v1 /\ v1 <= v2
        ==> ?C e. &0 < e /\
                  !h g w z. g IN group_carrier modular_group /\
                            v1 <= Im w /\ Im w <= v2 /\ &1 / &2 <= Im z
                            ==> norm(theta_km d0 r h w (fractional_linear g z))
                                <= C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(&128 * &d0):real`; `64 * d0`; `v1:real`; `v2:real`]
    THETA_KM_GEN_CUSP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[IN_UPPER_HALFPLANE; theta_km;
    THETA_KM_GEN_SUBST_INV; KM_WEIGHT_BOUND; KM_WEIGHT_SUBST_PERIODIC;
    GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The sums over one discriminant along the modular group. The sums at g z   *)
(* are the sums at z with the weight q |-> km_weight d0 r h (q o g^-1),      *)
(* which has the mean value 0 on the forms (0,b,c) as well; on the upper     *)
(* half-plane the function z |-> sg_coeff W D t (g z) is the Gaussian sum    *)
(* with that weight, and so the two have the same derivative d/dz.           *)
(* ------------------------------------------------------------------------- *)

let KMC_BOUND_WEAKEN = prove
 (`!x c c' e e' y.
        x <= c * exp(--(e * y pow 2)) /\ abs c <= c' /\ e' <= e
        ==> x <= c' * exp(--(e' * y pow 2))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `c * exp(--(e * y pow 2))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `c' * exp(--(e * y pow 2))` THEN
  ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_LE_LMUL; REAL_EXP_MONO_LE;
    REAL_LE_NEG2; REAL_LE_POW_2]);;

let KM_COEFF_CUSP_ROUTE = prove
 (`!d0 r D t1 t2.
        ODD d0 /\ squarefree d0 /\ ~(d0 = 1) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 < e /\
                  !h g t z.
                     g IN group_carrier modular_group /\
                     t1 <= t /\ t <= t2 /\ &1 / &2 <= Im z
                     ==> norm(km_coeff
                               (\q. Cx(real_of_int(km_weight d0 r h q)))
                               D t (fractional_linear g z)) <=
                         C * exp(--(e * Im z pow 2)) /\
                         norm(sg_coeff
                               (\q. Cx(real_of_int(km_weight d0 r h q)))
                               D t (fractional_linear g z)) <=
                         C * exp(--(e * Im z pow 2)) /\
                         norm(wirtinger_dz
                               (\z. sg_coeff
                                     (\q. Cx(real_of_int(km_weight d0 r h q)))
                                     D t (fractional_linear g z)) z) <=
                         C * exp(--(e * Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(64 * d0 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`64 * d0`; `D:int`; `t1:real`; `t2:real`] SG_COEFF_CUSP) THEN
  MP_TAC(SPECL [`64 * d0`; `D:int`; `t1:real`; `t2:real`] KM_COEFF_CUSP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C1:real`; `e1:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`C2:real`; `e2:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`abs(C1:real) + abs(C2:real)`; `min (e1:real) e2`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `wirtinger_dz
     (\z. sg_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                   D t (fractional_linear g z)) z =
    wirtinger_dz
     (sg_coeff
       (\q. Cx(real_of_int
                (km_weight d0 r h
                  (form_subst (group_inv modular_group g) q)))) D t) z`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[KMC_WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN; OPEN_UPPER_HALFPLANE;
      SG_COEFF_SUBST_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[KM_COEFF_SUBST_INV; SG_COEFF_SUBST_INV] THEN
  ABBREV_TAC
   `W = \q. Cx(real_of_int
                (km_weight d0 r h
                  (form_subst (group_inv modular_group g) q)))` THEN
  SUBGOAL_THEN
   `(!q. norm((W:int#int#int->complex) q) <= &1) /\
    (!b c. W(&0,b,c + &(64 * d0)) = W(&0,b,c)) /\
    (!b. vsum (0..64 * d0 - 1) (\j. W(&0,b,&j)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[KM_WEIGHT_BOUND; KM_WEIGHT_SUBST_PERIODIC;
      KM_WEIGHT_MEAN; GROUP_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[KMC_BOUND_WEAKEN]);;
