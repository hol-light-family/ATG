(* ========================================================================= *)
(* The theta kernel of level 32 on the lattice of the integral binary        *)
(* quadratic forms, twisted by a genus character: its weight and its laws    *)
(* under the change of sign of the class and under the translation of the    *)
(* modular variable.                                                         *)
(*                                                                           *)
(* A form a X^2 + b X Y + c Y^2 with integer coefficients is the triple      *)
(* q = (a,b,c), with the discriminant D = b^2 - 4 a c, as in                 *)
(* Modular/ternary_theta.ml; z and w are points of the upper half-plane and  *)
(* e(u) = exp(2 pi i u). Let d0 be a natural number, r an integer (in the    *)
(* applications a square root of -d0 modulo 128) and h an integer, which     *)
(* counts modulo 64.                                                         *)
(*                                                                           *)
(*   km_weight d0 r h (a,b,c)  form_genus_character d0 (a,b,c) if 32 | a and *)
(*                          b = r h (mod 64), and 0 otherwise                *)
(*   theta_km d0 r h w z    the kernel theta_km_gen of scale 128 d0 with     *)
(*                          that weight: the sum over all forms q of         *)
(*                          km_weight d0 r h q * e(-D w / (128 d0)) *        *)
(*                          km_schwartz (pi Im w / (32 d0)) q z              *)
(*                                                                           *)
(* The weight. Its values are 0, 1 and -1 (KM_WEIGHT_BOUND).                 *)
(*   KM_WEIGHT_SUBST:    for d0 odd and squarefree and g in Gamma_0(32) the  *)
(*                       forms q o g = form_subst g q and q have the same    *)
(*                       weight                                              *)
(*   KM_WEIGHT_NEG:      for d0 squarefree, d0 = 3 (mod 4), the weight of    *)
(*                       the class -h at the form -q is minus the weight of  *)
(*                       the class h at q                                    *)
(*   KM_WEIGHT_PERIODIC: the weight depends on h modulo 64 only              *)
(*   KM_WEIGHT_DISC:     for d0 odd and r^2 = -d0 (mod 128), a form of       *)
(*                       weight not 0 has D = -d0 d with d = h^2 (mod 128)   *)
(*                                                                           *)
(* The kernel.                                                               *)
(*   THETA_KM_NEG:       theta_km d0 r (-h) w z = -theta_km d0 r h w z for   *)
(*                       d0 squarefree, d0 = 3 (mod 4)                       *)
(*   THETA_KM_PERIODIC:  theta_km d0 r (h + 64) w z = theta_km d0 r h w z    *)
(*   THETA_KM_TRANSLATION: for d0 odd and r^2 = -d0 (mod 128),               *)
(*                       theta_km d0 r h (w + 1) z =                         *)
(*                       e(h^2 / 128) theta_km d0 r h w z, stated as         *)
(*                       dweil_t 32 (\j. theta_km d0 r j w z) h: the law     *)
(*                       under T of a vector for the Weil representation of  *)
(*                       the discriminant form Z/64 with x^2 / 128 (the      *)
(*                       second clause of dweil_automorphic 32,              *)
(*                       Modular/weil_representation.ml)                     *)
(*                                                                           *)
(* The proofs. Let g be the matrix (al be; ga de) of determinant 1 with      *)
(* 32 | ga. The first coefficient of q o g is a al^2 + ga (b al + c ga);     *)
(* al is a unit modulo 32, so 32 divides it exactly if 32 | a                *)
(* (KMW_SUBST_DIVIDES). The middle coefficient is                            *)
(* b + 2 (a al be + ga (b be + c de)), which is b modulo 64 if 32 | a        *)
(* (KMW_SUBST_CONG). The genus character is invariant under the modular      *)
(* group (FORM_GENUS_CHARACTER_FORM_SUBST). This is KM_WEIGHT_SUBST. The     *)
(* form -q is the multiple of q by -1, with the character (-1 / d0) = -1     *)
(* times that of q                                                           *)
(* (FORM_GENUS_CHARACTER_SCALE), and the two congruences are those of q and  *)
(* h; the functions D and Q of a form at a point do not change under         *)
(* q |-> -q, so the kernel with the weight q |-> W(-q) is the kernel with    *)
(* the weight W (KMW_THETA_KM_GEN_NEG). A form of weight not 0 has d0 | D,   *)
(* and D = b^2 = r^2 h^2 = -d0 h^2 (mod 128), where d0 is a unit modulo 128  *)
(* (KMW_DISC_CONG). The term of q in a kernel of scale m is multiplied by    *)
(* e(-D / m) under w |-> w + 1 (KMW_KM_TERM_TRANSLATION); so a kernel whose  *)
(* weight vanishes outside the forms with e(-D / m) = u is multiplied by u   *)
(* (KMW_THETA_KM_GEN_TRANSLATION); here m = 128 d0, -D / m = d / 128 and     *)
(* u = e(h^2 / 128). THETA_KM_NEG and THETA_KM_TRANSLATION use that the      *)
(* family of the kernel is summable for w and z in the upper half-plane      *)
(* (KM_TERM_SUMMABLE): the sum of a family that is not summable is not       *)
(* linear in the family.                                                     *)
(*                                                                           *)
(* Sources: B. H. Gross, W. Kohnen and D. Zagier, Heegner points and         *)
(* derivatives of L-series. II (Mathematische Annalen 278, 1987), for the    *)
(* forms [a,b,c] with the level dividing a and b in a class modulo twice the *)
(* level, and for the genus character on them, which is invariant under      *)
(* Gamma_0 of the level; J. H. Bruinier and J. Funke, Traces of CM values of *)
(* modular functions (Journal fuer die reine und angewandte Mathematik 594,  *)
(* 2006), for the theta kernel of Kudla and Millson on the lattice of these  *)
(* forms and its components; C. Alfes and S. Ehlen, Twisted traces of CM     *)
(* values of weak Maass forms (Journal of Number Theory 133, 2013), for the  *)
(* kernel twisted by a genus character; R. E. Borcherds, Automorphic forms   *)
(* with singularities on Grassmannians (Inventiones mathematicae 132, 1998), *)
(* for the Weil representation of a discriminant form and the law under T    *)
(* of its vectors.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

needs "Modular/ternary_theta_sums.ml";;
needs "Modular/weil_representation.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let km_weight = new_definition
 `km_weight (d0:num) (r:int) (h:int) (a:int,b:int,c:int) =
        if (&32:int) divides a /\ (b == r * h) (mod &64)
        then form_genus_character d0 (a,b,c) else &0`;;

let theta_km = new_definition
 `theta_km (d0:num) (r:int) (h:int) (w:complex) (z:complex) =
        theta_km_gen (&128 * &d0)
                     (\q. Cx(real_of_int(km_weight d0 r h q))) w z`;;

(* ------------------------------------------------------------------------- *)
(* The weight is bounded by 1, and it depends on h modulo 64 only.           *)
(* ------------------------------------------------------------------------- *)

let KM_WEIGHT_BOUND = prove
 (`!d0 r h q. norm(Cx(real_of_int(km_weight d0 r h q))) <= &1`,
  REWRITE_TAC[FORALL_PAIR_THM; km_weight; COMPLEX_NORM_CX] THEN
  ASM_SMT_TAC[FORM_GENUS_CHARACTER_CASES]);;

let KM_WEIGHT_PERIODIC = prove
 (`!d0 r h q. km_weight d0 r (h + &64) q = km_weight d0 r h q`,
  REWRITE_TAC[FORALL_PAIR_THM; km_weight] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_RULE
   `!b r h n:int. (b == r * (h + n)) (mod n) <=> (b == r * h) (mod n)`]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under Gamma_0(32). For the matrix (al be; ga de) of            *)
(* determinant 1 with n | ga, the first coefficient                          *)
(* a al^2 + b al ga + c ga^2 of the substituted form is divisible by n       *)
(* exactly if a is, and then the middle coefficient                          *)
(* 2 a al be + b (al de + be ga) + 2 c ga de is b modulo 2 n.                *)
(* ------------------------------------------------------------------------- *)

let KMW_SUBST_DIVIDES = prove
 (`!al be ga de a b c n:int.
        al * de - be * ga = &1 /\ n divides ga
        ==> (n divides (a * al pow 2 + b * al * ga + c * ga pow 2) <=>
             n divides a)`,
  CONV_TAC INTEGER_RULE);;

let KMW_SUBST_CONG = prove
 (`!al be ga de a b c n:int.
        al * de - be * ga = &1 /\ n divides ga /\ n divides a
        ==> (&2 * a * al * be + b * (al * de + be * ga) +
             &2 * c * ga * de == b) (mod (&2 * n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides; int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y:int` SUBST1_TAC)
   (X_CHOOSE_THEN `x:int` SUBST1_TAC))) THEN
  DISCH_TAC THEN
  EXISTS_TAC `x * al * be + b * be * y + c * y * de:int` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let KM_WEIGHT_SUBST = prove
 (`!d0 r h g q.
        ODD d0 /\ squarefree d0 /\ g IN congruence_subgroup_0 32
        ==> km_weight d0 r h (form_subst g q) = km_weight d0 r h q`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`al:int`; `be:int`; `ga:int`; `de:int`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`d0:num`; `ring_mat2 al be ga de:int^2^2`; `a:int,b:int,c:int`]
   FORM_GENUS_CHARACTER_FORM_SUBST) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT]) THEN
  REWRITE_TAC[FORM_SUBST_MAT2; km_weight] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[KMW_SUBST_DIVIDES] THEN
  ASM_CASES_TAC `(&32:int) divides a` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`al:int`; `be:int`; `ga:int`; `de:int`; `a:int`; `b:int`; `c:int`;
    `&32:int`] KMW_SUBST_CONG) THEN
  ASM_REWRITE_TAC[INT_ARITH `&2 * &32:int = &64`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP (INTEGER_RULE
   `!x y k n:int. (x == y) (mod n)
                  ==> ((x == k) (mod n) <=> (y == k) (mod n))`) th]));;

(* ------------------------------------------------------------------------- *)
(* The change of sign. For d0 = 3 (mod 4) the Jacobi symbol (-1 / d0) is -1, *)
(* so the genus character of -q is minus that of q; 32 | -a and              *)
(* -b = r (-h) (mod 64) are the conditions on a, b and h.                    *)
(* ------------------------------------------------------------------------- *)

let KMW_MOD4 = prove
 (`!n. (n == 3) (mod 4) ==> ODD n /\ ~((n == 1) (mod 4))`,
  GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `2`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let KM_WEIGHT_NEG = prove
 (`!d0 r h a b c.
        squarefree d0 /\ (d0 == 3) (mod 4)
        ==> km_weight d0 r (--h) (--a,--b,--c) =
            --(km_weight d0 r h (a,b,c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o MATCH_MP KMW_MOD4)) THEN
  REWRITE_TAC[km_weight; INT_DIVIDES_RNEG; INTEGER_RULE
   `!b r h n:int. (--b == r * --h) (mod n) <=> (b == r * h) (mod n)`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_NEG_0] THEN
  MP_TAC(SPECL [`d0:num`; `-- &1:int`; `a:int`; `b:int`; `c:int`]
    FORM_GENUS_CHARACTER_SCALE) THEN
  ASM_REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INT_JACOBI_MINUS1; INT_ABS_NUM; GSYM num_divides;
    GSYM num_congruent; DIVIDES_2; NOT_EVEN; INT_MUL_LNEG; INT_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The discriminants of the forms of weight not 0. If n | a,                 *)
(* b = r h (mod 2 n) and r^2 = -m (mod 4 n), then                            *)
(* D = b^2 - 4 a c = -m h^2 (mod 4 n); so if D = m e and m is coprime to     *)
(* 4 n, then -e = h^2 (mod 4 n).                                             *)
(* ------------------------------------------------------------------------- *)

let KMW_DISC_CONG = prove
 (`!m n r h a b c e:int.
        coprime(m,&4 * n) /\ (r pow 2 == --m) (mod (&4 * n)) /\
        n divides a /\ (b == r * h) (mod (&2 * n)) /\
        b pow 2 - &4 * a * c = m * e
        ==> (--e == h pow 2) (mod (&4 * n))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!m k e j:int. coprime(m,k) /\ k divides m * (e + j)
                  ==> (--e == j) (mod k)`) THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(r pow 2 == --m:int) (mod (&4 * n))`; `(n:int) divides a`;
    `(b:int == r * h) (mod (&2 * n))`;
    `b pow 2 - &4 * a * c = m * e:int`] THEN
  REWRITE_TAC[int_divides; int_congruent] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
  EXISTS_TAC `z * h pow 2 + r * h * y + n * y pow 2 - x * c:int` THEN
  MAP_EVERY UNDISCH_TAC
   [`r pow 2 - --m = (&4 * n) * z:int`; `a = n * x:int`;
    `b - r * h = (&2 * n) * y:int`;
    `b pow 2 - &4 * a * c = m * e:int`] THEN
  CONV_TAC INT_RING);;

let KM_WEIGHT_DISC = prove
 (`!d0 r h q.
        ODD d0 /\ (r pow 2 == -- &d0) (mod &128) /\
        ~(km_weight d0 r h q = &0)
        ==> ?d. form_disc q = --(&d0 * d) /\ (d == h pow 2) (mod &128)`,
  REWRITE_TAC[FORALL_PAIR_THM; km_weight; form_disc] THEN
  MAP_EVERY X_GEN_TAC
   [`d0:num`; `r:int`; `h:int`; `a:int`; `b:int`; `c:int`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FGCH_EQ_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT1))) THEN
  GEN_REWRITE_TAC LAND_CONV [int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN EXISTS_TAC `--e:int` THEN
  ASM_REWRITE_TAC[INT_MUL_RNEG; INT_NEG_NEG] THEN
  MP_TAC(SPECL
   [`&d0:int`; `&32:int`; `r:int`; `h:int`; `a:int`; `b:int`; `c:int`;
    `e:int`] KMW_DISC_CONG) THEN
  REWRITE_TAC[INT_ARITH `&4 * &32:int = &128 /\ &2 * &32:int = &64`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM num_coprime] THEN
  SUBST1_TAC(ARITH_RULE `128 = 2 EXP 7`) THEN
  ASM_REWRITE_TAC[COPRIME_REXP; COPRIME_2]);;

(* ------------------------------------------------------------------------- *)
(* The kernel: the period 64 in h.                                           *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_PERIODIC = prove
 (`!d0 r h w z. theta_km d0 r (h + &64) w z = theta_km d0 r h w z`,
  REWRITE_TAC[theta_km; KM_WEIGHT_PERIODIC]);;

(* ------------------------------------------------------------------------- *)
(* The family of the kernel is summable for d0 > 0 and w, z in the upper     *)
(* half-plane.                                                               *)
(* ------------------------------------------------------------------------- *)

let KMW_TERM_SUMMABLE = prove
 (`!d0 r h w z.
        ~(d0 = 0) /\ w IN upper_halfplane /\ z IN upper_halfplane
        ==> family_summable (:int#int#int)
              (\q. Cx(real_of_int(km_weight d0 r h q)) *
                   km_term (&128 * &d0) q w z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC KM_TERM_SUMMABLE THEN
  ASM_SMT_TAC[KM_WEIGHT_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The change of sign of the forms. The discriminant and the function Q of a *)
(* form at a point are the same for q and -q, hence so are the terms of the  *)
(* kernels; and q |-> -q permutes the forms. So the kernel with the weight   *)
(* q |-> W(-q) is the kernel with the weight W, for every weight and without *)
(* any hypothesis of convergence.                                            *)
(* ------------------------------------------------------------------------- *)

let KMW_FORM_NEG = prove
 (`(!a b c. form_disc(--a,--b,--c) = form_disc(a,b,c)) /\
   (!a b c z. form_qz (--a,--b,--c) z = form_qz (a,b,c) z)`,
  REWRITE_TAC[form_disc; form_qz; int_neg_th; CX_NEG;
    INT_ARITH `(--b:int) pow 2 - &4 * --a * --c = b pow 2 - &4 * a * c`;
    COMPLEX_RING `--a * z pow 2 + --b * z + --c:complex = --(a * z pow 2 + b *
    z + c)`; NORM_NEG]);;

let KMW_KM_TERM_NEG = prove
 (`!m a b c w z. km_term m (--a,--b,--c) w z = km_term m (a,b,c) w z`,
  REWRITE_TAC[km_term; km_schwartz; KMW_FORM_NEG]);;

let KMW_THETA_KM_GEN_NEG = prove
 (`!m W w z.
        theta_km_gen m (\(a,b,c). W(--a,--b,--c)) w z = theta_km_gen m W w z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_km_gen] THEN
  MP_TAC(ISPECL
   [`\(a:int,b:int,c:int). (--a,--b,--c)`; `(:int#int#int)`;
    `\q:int#int#int. W q * km_term m q w z`] FAMILY_SUM_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_UNIQUE_THM; EXISTS_PAIR_THM;
                PAIR_EQ] THEN
    ASM_SMT_TAC[INT_NEG_NEG];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; KMW_KM_TERM_NEG]]);;

let THETA_KM_NEG = prove
 (`!d0 r h w z.
        squarefree d0 /\ (d0 == 3) (mod 4) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km d0 r (--h) w z = --(theta_km d0 r h w z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM KMW_THETA_KM_GEN_NEG] THEN
  ASM_SIMP_TAC[KM_WEIGHT_NEG; theta_km_gen; GSYM FAMILY_SUM_NEG;
    KMW_TERM_SUMMABLE; SQUAREFREE_IMP_NZ] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; int_neg_th; CX_NEG;
              COMPLEX_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The translation w |-> w + 1. The term of a form q of discriminant D in a  *)
(* kernel of scale m is multiplied by e(-D / m), as Im(w + 1) = Im w. So if  *)
(* e(-D / m) has the same value u at all forms where a bounded weight W does *)
(* not vanish, the kernel with the weight W is multiplied by u.              *)
(* ------------------------------------------------------------------------- *)

let KMW_KM_TERM_TRANSLATION = prove
 (`!m q w z.
        km_term m q (w + Cx(&1)) z =
        cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(form_disc q) / m))) *
        km_term m q w z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[km_term; IM_ADD; IM_CX; REAL_ADD_RID;
    COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let KMW_THETA_KM_GEN_TRANSLATION = prove
 (`!m W B u w z.
        &0 < m /\ (!q. norm(W q) <= B) /\
        w IN upper_halfplane /\ z IN upper_halfplane /\
        (!q. ~(W q = Cx(&0))
             ==> cexp(--(Cx(&2) * Cx pi * ii *
                         Cx(real_of_int(form_disc q) / m))) = u)
        ==> theta_km_gen m W (w + Cx(&1)) z = u * theta_km_gen m W w z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km_gen] THEN
  MP_TAC(ISPECL
   [`(:int#int#int)`; `\q:int#int#int. W q * km_term m q w z`; `u:complex`]
   FAMILY_SUM_COMPLEX_LMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL KM_TERM_SUMMABLE) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `q:int#int#int` THEN
  DISCH_TAC THEN REWRITE_TAC[KMW_KM_TERM_TRANSLATION] THEN
  ASM_CASES_TAC `(W:int#int#int->complex) q = Cx(&0)` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The law under T. A form q of weight not 0 has D = -d0 d with              *)
(* d = h^2 (mod 128), so -D / (128 d0) = d / 128 and                         *)
(* e(-D / (128 d0)) = e(h^2 / 128).                                          *)
(* ------------------------------------------------------------------------- *)

let THETA_KM_TRANSLATION = prove
 (`!d0 r h w z.
        ODD d0 /\ (r pow 2 == -- &d0) (mod &128) /\
        w IN upper_halfplane /\ z IN upper_halfplane
        ==> theta_km d0 r h (w + Cx(&1)) z =
            dweil_t 32 (\j. theta_km d0 r j w z) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km; dweil_t] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  SUBGOAL_THEN `~(d0 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC KMW_THETA_KM_GEN_TRANSLATION THEN EXISTS_TAC `&1:real` THEN
  ASM_REWRITE_TAC[KM_WEIGHT_BOUND] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `q:int#int#int` THEN
  ASM_CASES_TAC `km_weight d0 r h q = &0` THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC_ALL KM_WEIGHT_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST1_TAC
   (SUBST1_TAC o SYM o MATCH_MP DWEIL_CEXP_CONG))) THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[int_neg_th; int_mul_th; int_of_num_th; COMPLEX_MUL_ASSOC;
              GSYM COMPLEX_MUL_RNEG; GSYM CX_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(d0 = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  CONV_TAC REAL_FIELD);;
