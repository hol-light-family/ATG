(* ========================================================================= *)
(* The Hecke correspondence of degree 4 at the prime 3 on binary quadratic   *)
(* forms of level M: the forms of discriminant 9 D above the forms of        *)
(* discriminant D, for 4 | M and 3 not dividing M.                           *)
(*                                                                           *)
(* A form is a triple (a,b,c) of integers as in Modular/heegner_forms.ml,    *)
(* with the substitutions q o g = form_subst g q.                            *)
(*                                                                           *)
(*   hecke3_forms (a,b,c)   the four NEIGHBOURS of the form q = (a,b,c): the *)
(*                          forms q o [1,0;0,3] = (a,3 b,9 c) and            *)
(*                          q o [3,-j;0,1] = (9 a,3 b - 6 a j,               *)
(*                          a j^2 - b j + c), j = 0, 1, 2. For a positive    *)
(*                          definite form with the root z their roots are    *)
(*                          3 z and (z + j) / 3.                             *)
(*                                                                           *)
(* The four matrices are the integer matrices [e,-j;0,f] with e f = 3, e > 0 *)
(* and 0 <= j < e (HK3_HECKE3_FORMS_SUBST): the adjugates of the matrices of *)
(* the Hecke operator T_3, and representatives of the sublattices of index 3 *)
(* of Z^2.                                                                   *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HEEGNER_FORMS_HECKE_3, HECKE3_FORMS: the neighbours of a form of        *)
(*     heegner_forms M D b0 lie in heegner_forms M (9 D) (3 b0).             *)
(*   FORM_ROOT_HECKE_3, HECKE3_FORMS_SUM: their roots; the sum of a map f    *)
(*     with values in an abelian group over the roots of the neighbours is   *)
(*     f(3 z) times the sum of the f((z + j) / 3), j = 0, 1, 2.              *)
(*   HECKE3_FORMS_IMPRIMITIVE: a neighbour that is divisible by 3 is 3 times *)
(*     a form of the same level, discriminant and class (3 not dividing M).  *)
(*   FORM_GENUS_CHARACTER_HECKE_3: for d squarefree, d = 3 (mod 4), and a    *)
(*     form of discriminant -d, the genus character of d at a neighbour that *)
(*     is not divisible by 3 is its value at the form. More generally        *)
(*     (HK3_GENUS_CHARACTER_SUBST) the character of q o g, g any integer     *)
(*     matrix, is that of q if no prime of d divides q o g.                  *)
(*   INT_JACOBI_3: for d = 3 (mod 4) the symbol (3 / d) is 0, 1, -1 for      *)
(*     d = 0, 2, 1 (mod 3).                                                  *)
(*   HECKE3_FORMS_PRIMITIVE_EXISTS: for d squarefree every form of           *)
(*     heegner_forms M (-9 d) (3 b0) that is not divisible by 3 is           *)
(*     equivalent under Gamma_0(M) to a neighbour of a form of               *)
(*     heegner_forms M (-d) b0.                                              *)
(*   HECKE3_FORMS_PRIMITIVE_UNIQUE: if neighbours n1 of q1 and n2 of q2 are  *)
(*     equivalent under Gamma_0(M) and not divisible by 3, then q1 and q2    *)
(*     are equivalent, and if q1 = q2 then n1 = n2.                          *)
(*   HECKE3_FORMS_IMPRIMITIVE_COUNT: for a set R of representatives of the   *)
(*     classes of heegner_forms M (-d) b0 and a form q0 of that set of       *)
(*     forms, the number of the pairs (q,n) of a form q of R and a neighbour *)
(*     n of q that is equivalent to 3 q0 is 1 + (-d / 3), that is, 1, 2, 0   *)
(*     for d = 0, 2, 1 (mod 3).                                              *)
(* So for the map (q,n) |-> class of n, from the pairs of a form q of R and  *)
(* a neighbour n of q to the classes of discriminant -9 d: the pairs with n  *)
(* not divisible by 3 are mapped bijectively onto the classes of the forms   *)
(* that are not divisible by 3, and the fibre over the class of 3 q0 has     *)
(* 1 + (-d / 3) elements.                                                    *)
(*                                                                           *)
(* Proofs. A form n of discriminant -9 d that is not divisible by 3 is       *)
(* divisible by 9 on exactly one sublattice of index 3 of Z^2; this gives    *)
(* the form below n and the congruence modulo 3 that makes g1 x adj(g2)      *)
(* divisible by 3 when (q1 o g1) o x = q2 o g2 (HK3_UNIQUE_MATRIX,           *)
(* HK3_QUOTIENT). For the forms divisible by 3 the correspondence is         *)
(* transposed: if q o m = 3 q0 with det m = 3, then q0 o adj(m) = 3 q, and   *)
(* by the Hermite normal form of the matrices of determinant 3 modulo        *)
(* Gamma_0(M) (HK3_HERMITE, HK3_HERMITE_UNIQUE) and                          *)
(* HEEGNER_FORMS_STABILIZER the neighbours of the forms of R that are        *)
(* equivalent to 3 q0 correspond to the neighbours of q0 that are divisible  *)
(* by 3 (the relation hk3_transposed, an auxiliary definition), whose number *)
(* is the number of the roots of q0 modulo 3 (HK3_DIVISIBLE_COUNT).          *)
(*                                                                           *)
(* The correspondence is that of Gross, Kohnen and Zagier, "Heegner points   *)
(* and derivatives of L-series. II" (the action of the Hecke operators on    *)
(* Heegner divisors, for the prime 3); see also Zagier, "Modular points,     *)
(* modular curves, modular surfaces and modular forms", and for forms,       *)
(* sublattices and orders Cox, "Primes of the form x^2 + n y^2".             *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 47 theorems of this file are kept.  *)

needs "Modular/heegner_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definition.                                                           *)
(* ------------------------------------------------------------------------- *)

let hecke3_forms = new_definition
 `hecke3_forms (a:int,b:int,c:int) =
        {(a,&3 * b,&9 * c),
         (&9 * a,&3 * b,c),
         (&9 * a,&3 * b - &6 * a,a - b + c),
         (&9 * a,&3 * b - &12 * a,&4 * a - &2 * b + c)}`;;

(* ------------------------------------------------------------------------- *)
(* The neighbours are forms of level M and discriminant 9 D in the class of  *)
(* 3 b0; their roots; the sum of a map over the roots of the neighbours.     *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_FORMS_HECKE_3 = prove
 (`!M D b0 a b c j.
        (a,b,c) IN heegner_forms M D b0
        ==> (a,&3 * b,&9 * c) IN heegner_forms M (&9 * D) (&3 * b0) /\
            (&9 * a,&3 * b - &6 * a * j,a * j pow 2 - b * j + c) IN
            heegner_forms M (&9 * D) (&3 * b0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_HEEGNER_FORMS; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `(b:int == b0) (mod (&2 * &M))` THEN CONV_TAC INTEGER_RULE;
    INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    UNDISCH_TAC `(&M:int) divides a` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(b:int == b0) (mod (&2 * &M))` THEN
    UNDISCH_TAC `(&M:int) divides a` THEN CONV_TAC INTEGER_RULE;
    INT_ARITH_TAC]);;

let FORM_ROOT_HECKE_3 = prove
 (`!a b c j.
        &0 < a /\ b pow 2 - &4 * a * c < &0
        ==> form_root(a,&3 * b,&9 * c) = Cx(&3) * form_root(a,b,c) /\
            form_root(&9 * a,&3 * b - &6 * a * j,a * j pow 2 - b * j + c) =
            (form_root(a,b,c) + Cx(real_of_int j)) / Cx(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FORM_ROOT) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  ABBREV_TAC `z = form_root(a,b,c)` THEN STRIP_TAC THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FORM_ROOT_UNIQUE THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX;
    int_add_th; int_sub_th; int_mul_th; int_pow_th; int_of_num_th; CX_ADD;
    CX_SUB; CX_MUL; CX_POW] THEN
  (REPEAT CONJ_TAC THENL
    [ASM_INT_ARITH_TAC;
     ASM_REAL_ARITH_TAC;
     POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD]));;

let HK3_IN_HECKE3_FORMS = prove
 (`!a b c n.
        n IN hecke3_forms (a,b,c) <=>
        n = (a,&3 * b,&9 * c) \/
        ?j. &0 <= j /\ j <= &2 /\
            n = (&9 * a,&3 * b - &6 * a * j,a * j pow 2 - b * j + c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke3_forms; IN_INSERT; NOT_IN_EMPTY; CONJ_ASSOC;
    INT_ARITH `&0 <= j /\ j <= &2 <=> (j:int) = &0 \/ j = &1 \/ j = &2`] THEN
  ASM_SMT_TAC[]);;

let HECKE3_FORMS = prove
 (`!M D b0 q n.
        q IN heegner_forms M D b0 /\ n IN hecke3_forms q
        ==> n IN heegner_forms M (&9 * D) (&3 * b0)`,
  REWRITE_TAC[FORALL_PAIR_THM; HK3_IN_HECKE3_FORMS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HEEGNER_FORMS_HECKE_3]);;

let HK3_GROUP_SUM_3 = prove
 (`!(G:A group) (f:K->A) a b c.
        abelian_group G /\ ~(a = b) /\ ~(a = c) /\ ~(b = c) /\
        f a IN group_carrier G /\ f b IN group_carrier G /\
        f c IN group_carrier G
        ==> group_sum G {a,b,c} f =
            group_mul G (f a) (group_mul G (f b) (f c))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; GROUP_SUM_SING; FINITE_RESTRICT;
               FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]);;

let HK3_GROUP_SUM_4 = prove
 (`!(G:A group) (f:K->A) a b c d.
        abelian_group G /\
        ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) /\
        ~(c = d) /\
        f a IN group_carrier G /\ f b IN group_carrier G /\
        f c IN group_carrier G /\ f d IN group_carrier G
        ==> group_sum G {a,b,c,d} f =
            group_mul G (f a) (group_sum G {b,c,d} f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; GROUP_SUM_SING; FINITE_RESTRICT;
               FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]);;

let HECKE3_FORMS_SUM = prove
 (`!(G:A group) (f:complex->A) a b c.
        abelian_group G /\ &0 < a /\ b pow 2 - &4 * a * c < &0 /\
        (!z. z IN upper_halfplane ==> f z IN group_carrier G)
        ==> group_sum G (hecke3_forms (a,b,c)) (\n. f(form_root n)) =
            group_mul G (f(Cx(&3) * form_root(a,b,c)))
              (group_sum G (0..2)
                 (\j. f((form_root(a,b,c) + Cx(&j)) / Cx(&3))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`] FORM_ROOT_HECKE_3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT1(SPEC `&0:int` th)) THEN
    MAP_EVERY (fun t -> MP_TAC(CONJUNCT2(SPEC t th)))
     [`&2:int`; `&1:int`; `&0:int`]) THEN
  REWRITE_TAC[int_of_num_th; INT_ARITH
   `&3 * b - &6 * a * &0:int = &3 * b /\
    a * &0 pow 2 - b * &0 + c = c /\
    &3 * b - &6 * a * &1 = &3 * b - &6 * a /\
    a * &1 pow 2 - b * &1 + c = a - b + c /\
    &3 * b - &6 * a * &2 = &3 * b - &12 * a /\
    a * &2 pow 2 - b * &2 + c = &4 * a - &2 * b + c`] THEN
  MP_TAC(SPEC_ALL FORM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = form_root(a,b,c)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[hecke3_forms] THEN CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  ASM_SMT_TAC[HK3_GROUP_SUM_4; HK3_GROUP_SUM_3; IN_UPPER_HALFPLANE; IM_MUL_CX;
    IM_DIV_CX; IM_ADD; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The symbol (3 / d) for d = 3 (mod 4), by the reciprocity law.             *)
(* ------------------------------------------------------------------------- *)

let INT_JACOBI_3 = prove
 (`!d. (d == 3) (mod 4)
       ==> int_jacobi(&3,&d) =
           if 3 divides d then &0 else if (d == 2) (mod 3) then &1 else -- &1`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d = 4 * d DIV 4 + 3` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MESON_TAC[DIVISION_SIMP; MULT_SYM];
    ALL_TAC] THEN
  SPEC_TAC(`d DIV 4`,`k:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[INT_JACOBI_NUMS; ARITH_EQ] THEN
  MP_TAC(SPECL [`d:num`; `3`] JACOBI_RECIPROCITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ODD_ADD; ODD_MULT] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(d - 1) DIV 2 * (3 - 1) DIV 2 = 2 * k + 1` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_POW_NEG; INT_POW_ONE; EVEN_ADD; EVEN_MULT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_CONV `prime 3`] THEN
  ONCE_REWRITE_TAC[GSYM JACOBI_MOD] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(ARITH_RULE `d MOD 3 < 3`) THEN
  SPEC_TAC(`d MOD 3`,`r:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[JACOBI_1; JACOBI_OF_2_CASES; CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* A neighbour that is divisible by 3 is 3 times a form of the same level,   *)
(* discriminant and class.                                                   *)
(* ------------------------------------------------------------------------- *)

let HK3_PRIME_3 = prove
 (`int_prime(&3)`,
  REWRITE_TAC[INT_PRIME] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
  REWRITE_TAC[]);;

let HK3_DIVISIBLE = prove
 (`!x y z:int.
        (?a b c. (x,y,z) = (&3 * a,&3 * b,&3 * c)) <=>
        &3 divides x /\ &3 divides y /\ &3 divides z`,
  REWRITE_TAC[PAIR_EQ; int_divides] THEN MESON_TAC[]);;

let HECKE3_FORMS_IMPRIMITIVE = prove
 (`!M d b0 q a b c.
        coprime(M,3) /\ q IN heegner_forms M (-- &d) b0 /\
        (&3 * a,&3 * b,&3 * c) IN hecke3_forms q
        ==> (a,b,c) IN heegner_forms M (-- &d) b0`,
  REWRITE_TAC[FORALL_PAIR_THM; HK3_IN_HECKE3_FORMS; IN_HEEGNER_FORMS;
              PAIR_EQ; num_coprime; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `d:num`; `b0:int`; `A:int`; `B:int`; `C:int`;
    `a:int`; `b:int`; `c:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   STRIP_ASSUME_TAC MP_TAC)) THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `b:int = B /\ c:int = &3 * C`
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_THEN `&3 * a:int = A` (SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_INT_ARITH_TAC;
      UNDISCH_TAC `(&M:int) divides &3 * a` THEN
      UNDISCH_TAC `coprime(&M:int,&3)` THEN
      SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(B:int) pow 2 - &4 * (&3 * a) * C = -- &d` THEN
      INT_ARITH_TAC];
    SUBGOAL_THEN
     `a:int = &3 * A /\ b:int = B - &2 * A * j /\
      C:int = &3 * c - A * j pow 2 + B * j`
     (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_INT_ARITH_TAC;
      UNDISCH_TAC `(&M:int) divides A` THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(B:int == b0) (mod (&2 * &M))` THEN
      UNDISCH_TAC `(&M:int) divides A` THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The genus character of a form q o g, for any integer matrix g, is that of *)
(* q if no prime of d divides the three coefficients of q o g: an integer    *)
(* prime to d that q o g represents is represented by q. The neighbours are  *)
(* the forms q o g for the four matrices g = [e,-j;0,f] with e f = 3, e > 0  *)
(* and 0 <= j < e (the upper triangular matrices of determinant 3 in Hermite *)
(* normal form), and a form of squarefree discriminant -d is primitive.      *)
(* ------------------------------------------------------------------------- *)

let HK3_GENUS_CHARACTER_SUBST = prove
 (`!d a b c p q r s.
        ODD d /\ squarefree d /\ (&d:int) divides (b pow 2 - &4 * a * c) /\
        (!l. prime l /\ l divides d
             ==> ~((&l:int) divides (a * p pow 2 + b * p * r + c * r pow 2) /\
                   (&l:int) divides
                   (&2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s) /\
                   (&l:int) divides (a * q pow 2 + b * q * s + c * s pow 2)))
        ==> form_genus_character d
              (a * p pow 2 + b * p * r + c * r pow 2,
               &2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s,
               a * q pow 2 + b * q * s + c * s pow 2) =
            form_genus_character d (a,b,c)`,
  let represents = INT_ARITH
   `((a:int) * p pow 2 + b * p * r + c * r pow 2) * x pow 2 +
    (&2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s) * x * y +
    (a * q pow 2 + b * q * s + c * s pow 2) * y pow 2 =
    a * (p * x + q * y) pow 2 + b * (p * x + q * y) * (r * x + s * y) +
    c * (r * x + s * y) pow 2` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SQUAREFREE_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`(a:int) * p pow 2 + b * p * r + c * r pow 2`;
    `&2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s:int`;
    `(a:int) * q pow 2 + b * q * s + c * s pow 2`; `d:num`]
   FGCH_COPRIME_VALUE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[represents] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`d:num`; `(a:int) * p pow 2 + b * p * r + c * r pow 2`;
    `&2 * a * p * q + b * (p * s + q * r) + &2 * c * r * s:int`;
    `(a:int) * q pow 2 + b * q * s + c * s pow 2`; `x:int`; `y:int`]
   FORM_GENUS_CHARACTER_REPRESENTS) THEN
  MP_TAC(SPECL
   [`d:num`; `a:int`; `b:int`; `c:int`;
    `p * x + q * y:int`; `r * x + s * y:int`]
   FORM_GENUS_CHARACTER_REPRESENTS) THEN
  ASM_REWRITE_TAC[represents; INT_ARITH
   `(&2 * (a:int) * p * q + b * (p * s + q * r) + &2 * c * r * s) pow 2 -
    &4 * (a * p pow 2 + b * p * r + c * r pow 2) *
         (a * q pow 2 + b * q * s + c * s pow 2) =
    (p * s - q * r) pow 2 * (b pow 2 - &4 * a * c)`] THEN
  DISCH_THEN SUBST1_TAC THEN ANTS_TAC THENL
   [UNDISCH_TAC `(&d:int) divides b pow 2 - &4 * a * c` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let HK3_INDEX = prove
 (`!e f j:int.
        &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e <=>
        e = &1 /\ f = &3 /\ j = &0 \/
        e = &3 /\ f = &1 /\ &0 <= j /\ j <= &2`,
  ASM_SMT_TAC[HK3_PRIME_3; int_prime; int_divides]);;

let HK3_HECKE3_FORMS_SUBST = prove
 (`!q n. n IN hecke3_forms q <=>
         ?e f j. &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e /\
                 n = form_subst (ring_mat2 e (--j) (&0) f) q`,
  REWRITE_TAC[FORALL_PAIR_THM; HK3_IN_HECKE3_FORMS; FORM_SUBST_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `a':int`; `b':int`; `c':int`] THEN
  REWRITE_TAC[PAIR_EQ] THEN EQ_TAC THENL
   [STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `&3:int`; `&0:int`];
      MAP_EVERY EXISTS_TAC [`&3:int`; `&1:int`; `j:int`]] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
     (X_CHOOSE_THEN `j:int` MP_TAC))) THEN
    REWRITE_TAC[TAUT
     `a /\ b /\ c /\ d /\ e <=> (a /\ b /\ c /\ d) /\ e`; HK3_INDEX] THEN
    ASM_SMT_TAC[]]);;

let HK3_PRIMITIVE = prove
 (`!d a b c l.
        squarefree d /\ b pow 2 - &4 * a * c = -- &d /\ prime l
        ==> ~((&l:int) divides a /\ (&l:int) divides b /\
              (&l:int) divides c)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `squarefree d` THEN REWRITE_TAC[squarefree] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [REWRITE_TAC[num_divides; GSYM INT_OF_NUM_POW] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!l d e:int. l divides e /\ e = --d ==> l divides d`) THEN
    EXISTS_TAC `(b:int) pow 2 - &4 * a * c` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE;
    ASM_MESON_TAC[PRIME_1]]);;

let HK3_ODD = prove
 (`!d. (d == 3) (mod 4) ==> ODD d`,
  GEN_TAC THEN REWRITE_TAC[CONG; ODD_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`; `2`; `2`] MOD_MOD) THEN
  ASM_SMT_TAC[]);;

let FORM_GENUS_CHARACTER_HECKE_3 = prove
 (`!M d b0 q n.
        squarefree d /\ (d == 3) (mod 4) /\
        q IN heegner_forms M (-- &d) b0 /\ n IN hecke3_forms q /\
        ~(?a b c. n = (&3 * a,&3 * b,&3 * c))
        ==> form_genus_character d n = form_genus_character d q`,
  REWRITE_TAC[FORALL_PAIR_THM; HK3_HECKE3_FORMS_SUBST; IN_HEEGNER_FORMS] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `d:num`; `b0:int`; `a:int`; `b:int`; `c:int`;
    `a':int`; `b':int`; `c':int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int`
     (X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC))) MP_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_pair o lhand o concl)) THEN
  REWRITE_TAC[FORM_SUBST_MAT2; HK3_DIVISIBLE] THEN DISCH_TAC THEN
  MATCH_MP_TAC HK3_GENUS_CHARACTER_SUBST THEN
  ASM_SIMP_TAC[HK3_ODD] THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `l = 3` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HK3_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(&l:int,&3)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME;
                  PRIME_CONV `prime 3`];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   (can (find_term (fun t -> t = `&l:int`)) o concl))) THEN
  UNDISCH_TAC `e * f:int = &3` THEN
  SPEC_TAC(`&3:int`,`n:int`) THEN SPEC_TAC(`&l:int`,`l:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Every form of discriminant -9 d in the class of 3 b0 that is not          *)
(* divisible by 3 is equivalent under Gamma_0(M) to a neighbour of a form of *)
(* discriminant -d. If 3 divides a' then 9 divides a' and 3 divides b', and  *)
(* (a',b',c') is the neighbour (9 a,3 b,c) of (a,b,c); otherwise, with t     *)
(* such that 3 divides b' - 2 a' t, the form composed with the translation   *)
(* by -t is (a',3 b,9 c).                                                    *)
(* ------------------------------------------------------------------------- *)

let HK3_COPRIME_3 = prove
 (`coprime(&2:int,&3) /\ coprime(&4:int,&3)`,
  REWRITE_TAC[GSYM num_coprime] THEN
  CONV_TAC(ONCE_DEPTH_CONV COPRIME_CONV) THEN REWRITE_TAC[]);;

let HECKE3_FORMS_PRIMITIVE_EXISTS = prove
 (`!M d b0 q'.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        q' IN heegner_forms M (-- &9 * &d) (&3 * b0) /\
        ~(?a b c. q' = (&3 * a,&3 * b,&3 * c))
        ==> ?q n x. q IN heegner_forms M (-- &d) b0 /\ n IN hecke3_forms q /\
                    x IN congruence_subgroup_0 M /\ q' = form_subst x n`,
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; HK3_DIVISIBLE;
              IN_HEEGNER_FORMS; num_coprime; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `d:num`; `b0:int`; `a':int`; `b':int`; `c':int`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(&3:int) divides a'` THENL
   [SUBGOAL_THEN `(&3:int) divides b'` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[HK3_PRIME_3] THEN
      UNDISCH_TAC `(&3:int) divides a'` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
      EXISTS_TAC `&4 * u * c' - &3 * &d:int` THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(c':int,&3)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
      SIMP_TAC[INT_PRIME_COPRIME_EQ; HK3_PRIME_3] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?u v:int. (a':int) = &3 * u /\ (b':int) = &3 * v`
     (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
       (CONJUNCTS_THEN SUBST_ALL_TAC)))
    THENL [ASM_MESON_TAC[int_divides]; ALL_TAC] THEN
    SUBGOAL_THEN `(&3:int) divides u` MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!n k u c:int. coprime(k,n) /\ coprime(c,n) /\ n divides k * u * c
                      ==> n divides u`) THEN
      MAP_EVERY EXISTS_TAC [`&4:int`; `c':int`] THEN
      ASM_REWRITE_TAC[HK3_COPRIME_3; int_divides] THEN
      EXISTS_TAC `(v:int) pow 2 + &d` THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    MAP_EVERY EXISTS_TAC
     [`a:int`; `v:int`; `c':int`; `&9 * a:int`; `&3 * v:int`; `c':int`;
      `ring_mat2 (&1:int) (&0) (&0) (&1)`] THEN
    REWRITE_TAC[FORM_SUBST_ID; IN_CONGRUENCE_SUBGROUP_0_MAT2; PAIR_EQ;
                HK3_IN_HECKE3_FORMS; INT_DIVIDES_0] THEN
    REPEAT CONJ_TAC THENL
     [ASM_INT_ARITH_TAC;
      UNDISCH_TAC `(&M:int) divides &3 * &3 * a` THEN
      UNDISCH_TAC `coprime(&M:int,&3)` THEN
      SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `(&3 * v:int == &3 * b0) (mod (&2 * &M))` THEN
      UNDISCH_TAC `coprime(&M:int,&3)` THEN
      MP_TAC(CONJUNCT1 HK3_COPRIME_3) THEN
      SPEC_TAC(`&3:int`,`n:int`) THEN SPEC_TAC(`&2:int`,`k:int`) THEN
      CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
      INT_ARITH_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a':int,&3)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; HK3_PRIME_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t v:int. (b':int) = &2 * a' * t + &3 * v`
   (X_CHOOSE_THEN `t:int` (X_CHOOSE_THEN `v:int` SUBST_ALL_TAC))
  THENL
   [MP_TAC(SPECL [`a':int`; `b':int`; `&2:int`; `&3:int`] (INTEGER_RULE
     `!a b k n:int. coprime(a,n) /\ coprime(k,n)
                    ==> ?t. n divides (b - k * a * t)`)) THEN
    ASM_REWRITE_TAC[HK3_COPRIME_3; int_divides] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:int` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0:int. (c':int) = &9 * c0 - a' * t pow 2 + (&2 * a' * t + &3 * v) * t`
   (X_CHOOSE_THEN `c0:int` SUBST_ALL_TAC)
  THENL
   [MP_TAC(SPECL
     [`a':int`; `&2:int`; `&3:int`;
      `a' * t pow 2 - (&2 * a' * t + &3 * v) * t + c':int`;
      `(v:int) pow 2 + &d`] (INTEGER_RULE
     `!a k n w z:int.
        coprime(a,n) /\ coprime(k,n) /\ (k * k) * a * w = (n * n) * z
        ==> (n * n) divides w`)) THEN
    ASM_REWRITE_TAC[HK3_COPRIME_3; int_divides] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`a':int`; `v:int`; `c0:int`; `a':int`; `&3 * v:int`; `&9 * c0:int`;
    `ring_mat2 (&1:int) t (&0) (&1)`] THEN
  ASM_REWRITE_TAC[FORM_SUBST_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; PAIR_EQ;
                  HK3_IN_HECKE3_FORMS; INT_DIVIDES_0] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `(&2 * a' * t + &3 * v:int == &3 * b0) (mod (&2 * &M))` THEN
    UNDISCH_TAC `(&M:int) divides a'` THEN
    UNDISCH_TAC `coprime(&M:int,&3)` THEN
    MP_TAC(CONJUNCT1 HK3_COPRIME_3) THEN
    SPEC_TAC(`&3:int`,`n:int`) THEN SPEC_TAC(`&2:int`,`k:int`) THEN
    CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[];
    INT_ARITH_TAC;
    INT_ARITH_TAC;
    INT_ARITH_TAC;
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A neighbour that is not divisible by 3 determines the class of its form,  *)
(* and the form determines the neighbour. Write the neighbours as q1 o g1    *)
(* and q2 o g2 with g = [e,-j;0,f]. If (q1 o g1) o x = q2 o g2 and q1 o g1   *)
(* is not divisible by 3, then the matrix g1 x adj(g2), of determinant 9, is *)
(* 3 y for an integer matrix y (a congruence modulo 3 on one entry of x,     *)
(* read off from the coefficient of q2 o g2 that is divisible by 9), and     *)
(* then y is in Gamma_0(M) and q1 o y = q2 (HK3_QUOTIENT, for all upper      *)
(* triangular g1, g2 of determinant 3). If q2 = q1, then y = I or -I by      *)
(* HEEGNER_FORMS_STABILIZER, and g1 x = g2 or -g2 forces g1 = g2.            *)
(* ------------------------------------------------------------------------- *)

let HK3_QUOTIENT = prove
 (`!M a1 b1 c1 a2 b2 c2 e1 f1 j1 e2 f2 j2 p q r s P Q R S.
        coprime(&M:int,&3) /\ e1 * f1 = &3 /\ e2 * f2 = &3 /\
        p * s - q * r = &1 /\ (&M:int) divides r /\
        f2 * (e1 * p - j1 * r) = &3 * P /\
        j2 * (e1 * p - j1 * r) + e2 * (e1 * q - j1 * s) = &3 * Q /\
        f1 * f2 * r = &3 * R /\
        f1 * (j2 * r + e2 * s) = &3 * S /\
        form_subst (ring_mat2 p q r s)
          (form_subst (ring_mat2 e1 (--j1) (&0) f1) (a1,b1,c1)) =
        form_subst (ring_mat2 e2 (--j2) (&0) f2) (a2,b2,c2)
        ==> ring_mat2 P Q R S IN congruence_subgroup_0 M /\
            form_subst (ring_mat2 P Q R S) (a1,b1,c1) = (a2,b2,c2)`,
  REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&M:int) divides R` ASSUME_TAC THENL
   [UNDISCH_TAC `f1 * f2 * r:int = &3 * R` THEN
    UNDISCH_TAC `(&M:int) divides r` THEN
    UNDISCH_TAC `coprime(&M:int,&3)` THEN
    SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let HK3_DIVIDES_3 = prove
 (`(!x:int. &3 divides &3 * x) /\ (!x:int. &3 divides &9 * x) /\
   (!x y:int. &3 divides &3 * x - &6 * y) /\
   (!x y:int. &3 divides &3 * x - &12 * y)`,
  REWRITE_TAC[int_divides] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `x:int`; EXISTS_TAC `&3 * x:int`;
    EXISTS_TAC `x - &2 * y:int`; EXISTS_TAC `x - &4 * y:int`] THEN
  INT_ARITH_TAC);;

let HK3_NOT_UNIT = prove
 (`!x:int. ~(&3 * x = &1) /\ ~(&3 * x = -- &1)`,
  ASM_SMT_TAC[]);;

let HK3_UNIQUE_MATRIX = prove
 (`!M a1 b1 c1 a2 b2 c2 n1 n2 p q r s.
        coprime(&M:int,&3) /\
        n1 IN hecke3_forms (a1,b1,c1) /\ n2 IN hecke3_forms (a2,b2,c2) /\
        ~(?a b c. n1 = (&3 * a,&3 * b,&3 * c)) /\
        p * s - q * r = &1 /\ (&M:int) divides r /\
        n2 = form_subst (ring_mat2 p q r s) n1
        ==> ?P Q R S.
              ring_mat2 P Q R S IN congruence_subgroup_0 M /\
              form_subst (ring_mat2 P Q R S) (a1,b1,c1) = (a2,b2,c2) /\
              ((P = &1 /\ Q = &0 /\ R = &0 /\ S = &1 \/
                P = -- &1 /\ Q = &0 /\ R = &0 /\ S = -- &1) /\
               (a2,b2,c2) = (a1,b1,c1)
               ==> n2 = n1)`,
  let div_tac nd x w =
    SUBGOAL_THEN (subst [x,`x:int`] `(&3:int) divides x`) MP_TAC THENL
     [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[HK3_PRIME_3] THEN
      MP_TAC(SPECL [`&3:int`; nd; subst [x,`x:int`] `(x:int) pow 2`]
        INT_PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[HK3_PRIME_3] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[int_divides] THEN EXISTS_TAC w THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[int_divides]]
  and quot_tac tms =
    MP_TAC(SPECL tms HK3_QUOTIENT) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ] THEN REPEAT CONJ_TAC THEN
      ASM_INT_ARITH_TAC;
      STRIP_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[HK3_IN_HECKE3_FORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "n1")
   (CONJUNCTS_THEN2 (LABEL_TAC "n2") (CONJUNCTS_THEN2 (LABEL_TAC "prim")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eq"))))))) THEN
  REMOVE_THEN "n1" (DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `j1:int` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  REMOVE_THEN "n2" (DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `j2:int` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  REMOVE_THEN "prim" (ASSUME_TAC o
    REWRITE_RULE[HK3_DIVISIBLE; HK3_DIVIDES_3]) THEN
  REMOVE_THEN "eq" (STRIP_ASSUME_TAC o
    REWRITE_RULE[FORM_SUBST_MAT2; PAIR_EQ]) THENL
   [div_tac `a1:int` `q:int`
     `&3 * (c2:int) - b1 * q * s - &3 * c1 * s pow 2` THEN
    DISCH_THEN(X_CHOOSE_THEN `q':int` SUBST_ALL_TAC) THEN
    quot_tac
     [`M:num`; `a1:int`; `b1:int`; `c1:int`; `a2:int`; `b2:int`; `c2:int`;
      `&1:int`; `&3:int`; `&0:int`; `&1:int`; `&3:int`; `&0:int`;
      `p:int`; `&3 * q':int`; `r:int`; `s:int`;
      `p:int`; `q':int`; `&3 * r:int`; `s:int`] THEN
    MAP_EVERY EXISTS_TAC [`p:int`; `q':int`; `&3 * r:int`; `s:int`] THEN
    ASM_SMT_TAC[];
    div_tac `a1:int` `p:int`
     `&3 * (a2:int) - b1 * p * r - &3 * c1 * r pow 2` THEN
    DISCH_THEN(X_CHOOSE_THEN `p':int` SUBST_ALL_TAC) THEN
    quot_tac
     [`M:num`; `a1:int`; `b1:int`; `c1:int`; `a2:int`; `b2:int`; `c2:int`;
      `&1:int`; `&3:int`; `&0:int`; `&3:int`; `&1:int`; `j2:int`;
      `&3 * p':int`; `q:int`; `r:int`; `s:int`;
      `p':int`; `j2 * p' + q:int`; `r:int`; `j2 * r + &3 * s:int`] THEN
    ASM_SMT_TAC[];
    div_tac `a1 * j1 pow 2 - b1 * j1 + c1:int` `s:int`
     `&3 * c2 - &3 * a1 * q pow 2 - (b1 - &2 * a1 * j1) * q * s:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `s':int` SUBST_ALL_TAC) THEN
    quot_tac
     [`M:num`; `a1:int`; `b1:int`; `c1:int`; `a2:int`; `b2:int`; `c2:int`;
      `&3:int`; `&1:int`; `j1:int`; `&1:int`; `&3:int`; `&0:int`;
      `p:int`; `q:int`; `r:int`; `&3 * s':int`;
      `&3 * p - j1 * r:int`; `q - j1 * s':int`; `r:int`; `s':int`] THEN
    MAP_EVERY EXISTS_TAC
     [`&3 * p - j1 * r:int`; `q - j1 * s':int`; `r:int`; `s':int`] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SMT_TAC[];
    div_tac `a1 * j1 pow 2 - b1 * j1 + c1:int` `r:int`
     `&3 * a2 - &3 * a1 * p pow 2 - (b1 - &2 * a1 * j1) * p * r:int` THEN
    DISCH_THEN(X_CHOOSE_THEN `r':int` SUBST_ALL_TAC) THEN
    quot_tac
     [`M:num`; `a1:int`; `b1:int`; `c1:int`; `a2:int`; `b2:int`; `c2:int`;
      `&3:int`; `&1:int`; `j1:int`; `&3:int`; `&1:int`; `j2:int`;
      `p:int`; `q:int`; `&3 * r':int`; `s:int`;
      `p - j1 * r':int`; `j2 * (p - j1 * r') + &3 * q - j1 * s:int`;
      `r':int`; `j2 * r' + s:int`] THEN
    MAP_EVERY EXISTS_TAC
     [`p - j1 * r':int`; `j2 * (p - j1 * r') + &3 * q - j1 * s:int`;
      `r':int`; `j2 * r' + s:int`] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THEN
    STRIP_TAC THEN
    UNDISCH_TAC `r':int = &0` THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `j2:int = j1` (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPEC `q:int` (INT_ARITH
     `!x:int. x <= -- &1 \/ x = &0 \/ &1 <= x`)) THENL
     [SUBGOAL_THEN `p:int = &1 /\ s:int = &1`
       (CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      ASM_INT_ARITH_TAC;
      SUBGOAL_THEN `p:int = -- &1 /\ s:int = -- &1`
       (CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      ASM_INT_ARITH_TAC]]);;

let HECKE3_FORMS_PRIMITIVE_UNIQUE = prove
 (`!M d b0 q1 q2 n1 n2 x.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        q1 IN heegner_forms M (-- &d) b0 /\ q2 IN heegner_forms M (-- &d) b0 /\
        n1 IN hecke3_forms q1 /\ n2 IN hecke3_forms q2 /\
        ~(?a b c. n1 = (&3 * a,&3 * b,&3 * c)) /\
        x IN congruence_subgroup_0 M /\ n2 = form_subst x n1
        ==> (?y. y IN congruence_subgroup_0 M /\ q2 = form_subst y q1) /\
            (q2 = q1 ==> n2 = n1)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`x:int^2^2`; `q2:int#int#int`; `q1:int#int#int`] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:int`; `b1:int`; `c1:int`; `a2:int`; `b2:int`; `c2:int`] THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; num_coprime; HK3_UNIQUE_MATRIX;
    HEEGNER_FORMS_STABILIZER; SQUAREFREE_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The integer matrices of determinant 3 whose lower left entry is divisible *)
(* by M are the products g x of one of the four matrices g = [e,-j;0,f],     *)
(* e f = 3, e > 0, 0 <= j < e, and an element x of Gamma_0(M), when 3 does   *)
(* not divide M (the Hermite normal form: g is determined by the lattice of  *)
(* the columns), and g is unique.                                            *)
(* ------------------------------------------------------------------------- *)

let HK3_MOD3_SOLVE = prove
 (`!u v:int. ~(&3 divides v)
             ==> ?j. &0 <= j /\ j < &3 /\ &3 divides (u + j * v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:int`; `v:int`; `&3:int`] (INTEGER_RULE
   `!u v n:int. coprime(n,v) ==> ?t. n divides (u + t * v)`)) THEN
  ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; HK3_PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  EXISTS_TAC `t rem &3` THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT; ARITH] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `!u v t j n:int. n divides (u + t * v)
                    ==> (j == t) (mod n) ==> n divides (u + j * v)`)) THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

let HK3_HERMITE = prove
 (`!M p q r s.
        coprime(&M:int,&3) /\ p * s - q * r = &3 /\ (&M:int) divides r
        ==> ?e f j p' q' r' s'.
                &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e /\
                p' * s' - q' * r' = &1 /\ (&M:int) divides r' /\
                p = e * p' - j * r' /\ q = e * q' - j * s' /\
                r = f * r' /\ s = f * s'`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(&3:int) divides r /\ (&3:int) divides s` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `r':int` SUBST_ALL_TAC)
     (X_CHOOSE_THEN `s':int` SUBST_ALL_TAC) o REWRITE_RULE[int_divides]) THEN
    MAP_EVERY EXISTS_TAC
     [`&1:int`; `&3:int`; `&0:int`; `p:int`; `q:int`; `r':int`; `s':int`] THEN
    REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN
    UNDISCH_TAC `(&M:int) divides &3 * r'` THEN
    UNDISCH_TAC `coprime(&M:int,&3)` THEN
    SPEC_TAC(`&3:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j:int. &0 <= j /\ j < &3 /\
            &3 divides (p + j * r) /\ &3 divides (q + j * s)`
  MP_TAC THENL
   [ASM_CASES_TAC `(&3:int) divides r` THENL
     [MP_TAC(SPECL [`q:int`; `s:int`] HK3_MOD3_SOLVE);
      MP_TAC(SPECL [`p:int`; `r:int`] HK3_MOD3_SOLVE)] THEN
    (ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`&3:int`; `s:int`; `p + j * r:int`]
        INT_PRIME_DIVPROD);
      MP_TAC(SPECL [`&3:int`; `r:int`; `q + j * s:int`]
        INT_PRIME_DIVPROD)] THEN
    REWRITE_TAC[HK3_PRIME_3] THEN
    (ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]]) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `w:int` o
      GEN_REWRITE_RULE I [int_divides]) THEN
    REWRITE_TAC[int_divides] THENL
     [EXISTS_TAC `r * w + &1:int`; EXISTS_TAC `s * w - &1:int`] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_TAC `p':int` o REWRITE_RULE[int_divides])
     (X_CHOOSE_TAC `q':int` o REWRITE_RULE[int_divides]))))) THEN
  MAP_EVERY EXISTS_TAC
   [`&3:int`; `&1:int`; `j:int`; `p':int`; `q':int`; `r:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let HK3_HERMITE_UNIQUE = prove
 (`!e f j e' f' j' p q r s p' q' r' s':int.
        &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e /\
        &0 < e' /\ e' * f' = &3 /\ &0 <= j' /\ j' < e' /\
        p * s - q * r = &1 /\ p' * s' - q' * r' = &1 /\
        e * p - j * r = e' * p' - j' * r' /\
        e * q - j * s = e' * q' - j' * s' /\
        f * r = f' * r' /\ f * s = f' * s'
        ==> e = e' /\ f = f' /\ j = j'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HK3_INDEX) THEN
  MP_TAC(SPECL [`e':int`; `f':int`; `j':int`] HK3_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THEN
  REWRITE_TAC[] THENL
   [SUBGOAL_THEN `r:int = &3 * r' /\ s:int = &3 * s'`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `p * s' - q * r':int` HK3_NOT_UNIT) THEN
    ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `r':int = &3 * r /\ s':int = &3 * s`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `p' * s - q' * r:int` HK3_NOT_UNIT) THEN
    ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `r':int = r /\ s':int = s`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `j - j':int = &3 * (q * p' - p * q')` MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      MP_TAC(SPEC `q * p' - p * q':int` (INT_ARITH
       `!x:int. x <= -- &1 \/ x = &0 \/ &1 <= x`)) THEN
      ASM_INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Substitutions and multiples of forms. The four neighbours of a form       *)
(* with a > 0 are different; two elements of Gamma_0(M) that give the same   *)
(* form from a form of level M differ by a sign (from                        *)
(* HEEGNER_FORMS_STABILIZER); equivalent multiples 3 q and 3 q' come from    *)
(* equivalent forms.                                                         *)
(* ------------------------------------------------------------------------- *)

let HK3_SUBST_3 = prove
 (`!g a b c a' b' c'.
        form_subst g (&3 * a,&3 * b,&3 * c) = (&3 * a',&3 * b',&3 * c') <=>
        form_subst g (a,b,c) = (a',b',c')`,
  REWRITE_TAC[FORALL_RING_MAT2; FORM_SUBST_MAT2; PAIR_EQ] THEN
  INT_ARITH_TAC);;

let HK3_NEIGHBOUR_INJECTIVE = prove
 (`!a b c e f j e' f' j'.
        &0 < a /\
        &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e /\
        &0 < e' /\ e' * f' = &3 /\ &0 <= j' /\ j' < e' /\
        form_subst (ring_mat2 e (--j) (&0) f) (a,b,c) =
        form_subst (ring_mat2 e' (--j') (&0) f') (a,b,c)
        ==> e = e' /\ f = f' /\ j = j'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL HK3_INDEX) THEN
  MP_TAC(SPECL [`e':int`; `f':int`; `j':int`] HK3_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THEN
  REWRITE_TAC[] THEN TRY ASM_INT_ARITH_TAC THEN
  SUBGOAL_THEN `a * (j - j'):int = &0` MP_TAC THENL
   [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_ENTIRE] THEN ASM_INT_ARITH_TAC]);;

let HK3_INT_RING_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhand(concl th)) = `:int`))) THEN
  CONV_TAC INT_RING;;

let HK3_STABILIZER = prove
 (`!M D b0 n p q r s p' q' r' s'.
        4 divides M /\ D < &0 /\ n IN heegner_forms M D b0 /\
        ring_mat2 p q r s IN congruence_subgroup_0 M /\
        ring_mat2 p' q' r' s' IN congruence_subgroup_0 M /\
        form_subst (ring_mat2 p q r s) n = form_subst (ring_mat2 p' q' r' s') n
        ==> p' = p /\ q' = q /\ r' = r /\ s' = s \/
            p' = --p /\ q' = --q /\ r' = --r /\ s' = --s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))) THEN
  MP_TAC(SPECL
   [`M:num`; `D:int`; `b0:int`;
    `ring_mat2 (s' * p - q' * r) (s' * q - q' * s)
               (p' * r - r' * p) (p' * s - r' * q):int^2^2`;
    `form_subst (ring_mat2 p' q' r' s') n`] HEEGNER_FORMS_STABILIZER) THEN
  ASM_SIMP_TAC[HEEGNER_FORMS_SUBST; GSYM FORM_SUBST_MUL;
    INTEGER_MATRIX_MUL_MAT2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CONGRUENCE_SUBGROUP_0_MAT2]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_EQ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [HK3_INT_RING_TAC;
      UNDISCH_TAC `(&M:int) divides r` THEN
      UNDISCH_TAC `(&M:int) divides r'` THEN CONV_TAC INTEGER_RULE;
      REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN HK3_INT_RING_TAC];
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    REPEAT CONJ_TAC THEN HK3_INT_RING_TAC]);;

let HK3_SUBST_INV = prove
 (`!M g q q'.
        g IN congruence_subgroup_0 M /\ form_subst g q = q'
        ==> ?h. h IN congruence_subgroup_0 M /\ q = form_subst h q'`,
  ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; IN_SUBGROUP_INV;
    FORM_SUBST_INV; SUBGROUP_OF_IMP_SUBSET]);;

let HK3_SCALED_EQUIVALENT = prove
 (`!M x x' a b c a' b' c'.
        x IN congruence_subgroup_0 M /\ x' IN congruence_subgroup_0 M /\
        form_subst x (&3 * a,&3 * b,&3 * c) =
        form_subst x' (&3 * a',&3 * b',&3 * c')
        ==> ?g. g IN congruence_subgroup_0 M /\
                (a',b',c') = form_subst g (a,b,c)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
  EXISTS_TAC
   `group_mul modular_group x (group_inv modular_group x')` THEN
  ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; HK3_SUBST_3; MODULAR_GROUP_MUL;
    FORM_SUBST_MUL; FORM_SUBST_INV; SUBGROUP_OF_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The transposition of the correspondence. A neighbour n = q o g of q and a *)
(* neighbour n0 = q0 o g0 of q0 are transposed (at the level M) if there are *)
(* y, y0 in Gamma_0(M) such that g0 y0 is the adjugate of g y, that is,      *)
(* (g y) (g0 y0) = 3, and n o y = 3 q0; then also n0 o y0 = 3 q. The         *)
(* relation is symmetric; every neighbour of q that is equivalent to 3 q0 is *)
(* transposed to a neighbour of q0; and the transposed neighbour is unique,  *)
(* because the stabilizers are {1,-1} and the Hermite normal form is unique. *)
(* ------------------------------------------------------------------------- *)

let hk3_transposed = new_definition
 `hk3_transposed (M:num) (a:int,b:int,c:int) (n:int#int#int)
                 (a0:int,b0:int,c0:int) (n0:int#int#int) <=>
        ?e f j e0 f0 j0 p q r s p0 q0 r0 s0.
            &0 < e /\ e * f = &3 /\ &0 <= j /\ j < e /\
            &0 < e0 /\ e0 * f0 = &3 /\ &0 <= j0 /\ j0 < e0 /\
            p * s - q * r = &1 /\ (&M:int) divides r /\
            p0 * s0 - q0 * r0 = &1 /\ (&M:int) divides r0 /\
            e0 * p0 - j0 * r0 = f * s /\
            e0 * q0 - j0 * s0 = j * s - e * q /\
            f0 * r0 = --(f * r) /\
            f0 * s0 = e * p - j * r /\
            n = form_subst (ring_mat2 e (--j) (&0) f) (a,b,c) /\
            n0 = form_subst (ring_mat2 e0 (--j0) (&0) f0) (a0,b0,c0) /\
            form_subst (ring_mat2 p q r s) n = (&3 * a0,&3 * b0,&3 * c0)`;;

let HK3_TRANSPOSED_SYM = prove
 (`!M a b c n a0 b0 c0 n0.
        hk3_transposed M (a,b,c) n (a0,b0,c0) n0
        ==> hk3_transposed M (a0,b0,c0) n0 (a,b,c) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hk3_transposed] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`e0:int`; `f0:int`; `j0:int`; `e:int`; `f:int`; `j:int`;
    `p0:int`; `q0:int`; `r0:int`; `s0:int`;
    `p:int`; `q:int`; `r:int`; `s:int`] THEN
  SUBGOAL_THEN
   `form_subst (ring_mat2 p0 q0 r0 s0) n0 = (&3 * a,&3 * b,&3 * c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `form_subst (ring_mat2 p q r s) n = (&3 * a0,&3 * b0,&3 * c0)` THEN
    ASM_REWRITE_TAC[FORM_SUBST_MAT2; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN HK3_INT_RING_TAC;
    ASM_SMT_TAC[]]);;

let HK3_TRANSPOSED_EXISTS = prove
 (`!M a b c n a0 b0 c0 y.
        coprime(&M:int,&3) /\ n IN hecke3_forms (a,b,c) /\
        y IN congruence_subgroup_0 M /\
        form_subst y n = (&3 * a0,&3 * b0,&3 * c0)
        ==> ?n0. hk3_transposed M (a,b,c) n (a0,b0,c0) n0`,
  REPEAT GEN_TAC THEN SPEC_TAC(`y:int^2^2`,`y:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
  REWRITE_TAC[HK3_HECKE3_FORMS_SUBST; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `f:int` (X_CHOOSE_THEN `j:int`
     STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL
   [`M:num`; `f * s:int`; `j * s - e * q:int`; `--(f * r):int`;
    `e * p - j * r:int`] HK3_HERMITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_DIVIDES_RNEG] THEN CONJ_TAC THENL
     [HK3_INT_RING_TAC;
      UNDISCH_TAC `(&M:int) divides r` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:int` (X_CHOOSE_THEN `f0:int`
   (X_CHOOSE_THEN `j0:int` (X_CHOOSE_THEN `p0:int` (X_CHOOSE_THEN `q0:int`
     (X_CHOOSE_THEN `r0:int` (X_CHOOSE_THEN `s0:int`
       STRIP_ASSUME_TAC))))))) THEN
  EXISTS_TAC `form_subst (ring_mat2 e0 (--j0) (&0) f0) (a0,b0,c0)` THEN
  REWRITE_TAC[hk3_transposed] THEN
  MAP_EVERY EXISTS_TAC
   [`e:int`; `f:int`; `j:int`; `e0:int`; `f0:int`; `j0:int`;
    `p:int`; `q:int`; `r:int`; `s:int`;
    `p0:int`; `q0:int`; `r0:int`; `s0:int`] THEN
  ASM_SMT_TAC[]);;

let HK3_TRANSPOSED_NEIGHBOURS = prove
 (`!M a b c n a0 b0 c0 n0.
        hk3_transposed M (a,b,c) n (a0,b0,c0) n0
        ==> n IN hecke3_forms (a,b,c) /\ n0 IN hecke3_forms (a0,b0,c0) /\
            ?x. x IN congruence_subgroup_0 M /\
                n = form_subst x (&3 * a0,&3 * b0,&3 * c0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hk3_transposed; HK3_HECKE3_FORMS_SUBST] THEN
  ASM_SMT_TAC[HK3_SUBST_INV; IN_CONGRUENCE_SUBGROUP_0_MAT2]);;

let HK3_TRANSPOSED_UNIQUE = prove
 (`!M D b0 a b c n a0 b1 c0 n0 n0'.
        4 divides M /\ D < &0 /\ (a,b,c) IN heegner_forms M D b0 /\
        hk3_transposed M (a,b,c) n (a0,b1,c0) n0 /\
        hk3_transposed M (a,b,c) n (a0,b1,c0) n0'
        ==> n0' = n0`,
  let choose names = EVERY_TCL (map X_CHOOSE_THEN names) STRIP_ASSUME_TAC in
  REPEAT GEN_TAC THEN REWRITE_TAC[hk3_transposed] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (choose [`e:int`; `f:int`; `j:int`; `e0:int`; `f0:int`; `j0:int`;
              `p:int`; `q:int`; `r:int`; `s:int`;
              `p0:int`; `q0:int`; `r0:int`; `s0:int`])
     (choose [`e':int`; `f':int`; `j':int`; `e0':int`; `f0':int`; `j0':int`;
              `p':int`; `q':int`; `r':int`; `s':int`;
              `p0':int`; `q0':int`; `r0':int`; `s0':int`]))))) THEN
  UNDISCH_TAC `n = form_subst (ring_mat2 e (--j) (&0) f) (a,b,c)` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL HK3_NEIGHBOUR_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_HEEGNER_FORMS];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM))] THEN
  SUBGOAL_THEN
   `form_subst (ring_mat2 e (--j) (&0) f) (a,b,c) IN
    heegner_forms M (&9 * D) (&3 * b0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HECKE3_FORMS; HK3_HECKE3_FORMS_SUBST];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `&9 * D:int`; `&3 * b0:int`;
    `form_subst (ring_mat2 e (--j) (&0) f) (a,b,c)`;
    `p:int`; `q:int`; `r:int`; `s:int`;
    `p':int`; `q':int`; `r':int`; `s':int`] HK3_STABILIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN
   (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MP_TAC(SPECL
     [`e0:int`; `f0:int`; `j0:int`; `e0':int`; `f0':int`; `j0':int`;
      `p0:int`; `q0:int`; `r0:int`; `s0:int`;
      `p0':int`; `q0':int`; `r0':int`; `s0':int`] HK3_HERMITE_UNIQUE);
    MP_TAC(SPECL
     [`e0:int`; `f0:int`; `j0:int`; `e0':int`; `f0':int`; `j0':int`;
      `p0:int`; `q0:int`; `r0:int`; `s0:int`;
      `--p0':int`; `--q0':int`; `--r0':int`; `--s0':int`]
     HK3_HERMITE_UNIQUE)] THEN
  (ANTS_TAC THENL
    [ASM_SMT_TAC[];
     DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
     ASM_REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Counting. Two sets related by a relation that is a bijection have the     *)
(* same number of elements. The number of the neighbours of a form of        *)
(* squarefree discriminant -d that are divisible by 3 is the number of the   *)
(* roots of the form on the projective line over the field of 3 elements:    *)
(* 1, 2, 0 for d = 0, 2, 1 modulo 3 (by the residues of the coefficients).   *)
(* ------------------------------------------------------------------------- *)

let HK3_CARD_EQ_RELATION = prove
 (`!(R:A->B->bool) s t.
        FINITE t /\
        (!x. x IN s ==> ?y. y IN t /\ R x y) /\
        (!y. y IN t ==> ?x. x IN s /\ R x y) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN t /\ R x y /\ R x' y
                  ==> x = x') /\
        (!x y y'. x IN s /\ y IN t /\ y' IN t /\ R x y /\ R x y'
                  ==> y = y')
        ==> CARD s = CARD t`,
  ASM_SMT_TAC[BIJECTIONS_CARD_EQ]);;

let HK3_CARD_PAIRS_RELATION = prove
 (`!(R:A->B->C->bool) (P:A->B->bool) t.
        FINITE t /\
        (!q n. P q n ==> ?y. y IN t /\ R q n y) /\
        (!y. y IN t ==> ?q n. P q n /\ R q n y) /\
        (!q n q' n' y. P q n /\ P q' n' /\ y IN t /\ R q n y /\ R q' n' y
                       ==> q = q' /\ n = n') /\
        (!q n y y'. P q n /\ y IN t /\ y' IN t /\ R q n y /\ R q n y'
                    ==> y = y')
        ==> CARD {(q,n) | P q n} = CARD t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HK3_CARD_EQ_RELATION THEN
  EXISTS_TAC `\(x:A#B) (y:C). (R:A->B->C->bool) (FST x) (SND x) y` THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
                  PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let HK3_CARD_RESTRICT_4 = prove
 (`!P (a:A) b c d.
        ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) /\ ~(c = d)
        ==> CARD {x | x IN {a,b,c,d} /\ P x} =
            (if P a then 1 else 0) + (if P b then 1 else 0) +
            (if P c then 1 else 0) + (if P d then 1 else 0)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; FINITE_INSERT; FINITE_EMPTY;
    NSUM_RESTRICT_SET; NSUM_CLAUSES] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC);;

let HK3_ROOTS_MOD3_CASES = prove
 (`!x:int. (x == &0) (mod &3) \/ (x == &1) (mod &3) \/ (x == &2) (mod &3)`,
  ASM_SMT_TAC[INT_REM_EQ]);;

let HK3_ROOTS_MOD3_LEMMA_1 = INTEGER_RULE
 `!a b c ra rb rc n:int.
      (a == ra) (mod n) /\ (b == rb) (mod n) /\ (c == rc) (mod n)
      ==> (n divides a <=> n divides ra) /\
          (n divides b <=> n divides rb) /\
          (n divides c <=> n divides rc) /\
          (n divides (a - b + c) <=> n divides (ra - rb + rc)) /\
          (n divides (&4 * a - &2 * b + c) <=>
           n divides (&4 * ra - &2 * rb + rc)) /\
          (n divides (&4 * a * c - b pow 2) <=>
           n divides (&4 * ra * rc - rb pow 2)) /\
          ((&4 * a * c - b pow 2 == &2) (mod n) <=>
           (&4 * ra * rc - rb pow 2 == &2) (mod n))`;;

let HK3_ROOTS_MOD3 = prove
 (`!d a b c.
        squarefree d /\ b pow 2 - &4 * a * c = -- &d
        ==> (if &3 divides a then 1 else 0) +
            (if &3 divides c then 1 else 0) +
            (if &3 divides (a - b + c) then 1 else 0) +
            (if &3 divides (&4 * a - &2 * b + c) then 1 else 0) =
            if 3 divides d then 1 else if (d == 2) (mod 3) then 2 else 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `a:int`; `b:int`; `c:int`; `3`] HK3_PRIMITIVE) THEN
  ASM_REWRITE_TAC[PRIME_CONV `prime 3`; num_divides; num_congruent] THEN
  SUBGOAL_THEN `&d:int = &4 * a * c - b pow 2` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY (fun t -> DISJ_CASES_THEN (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                       (SPEC t HK3_ROOTS_MOD3_CASES))
   [`a:int`; `b:int`; `c:int`] THEN
  POP_ASSUM(fun thc -> POP_ASSUM(fun thb -> POP_ASSUM(fun tha ->
    REWRITE_TAC[MATCH_MP HK3_ROOTS_MOD3_LEMMA_1 (CONJ tha (CONJ thb thc))])))
      THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0; GSYM INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let HK3_DIVISIBLE_COUNT = prove
 (`!d a b c.
        squarefree d /\ &0 < a /\ b pow 2 - &4 * a * c = -- &d
        ==> CARD {n | n IN hecke3_forms (a,b,c) /\
                      ?a' b' c'. n = (&3 * a',&3 * b',&3 * c')} =
            if 3 divides d then 1 else if (d == 2) (mod 3) then 2 else 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke3_forms] THEN
  MP_TAC(ISPECL
   [`\n:int#int#int. ?a' b' c'. n = (&3 * a',&3 * b',&3 * c')`;
    `(a:int,&3 * b:int,&9 * c:int)`; `(&9 * a:int,&3 * b:int,c:int)`;
    `(&9 * a:int,&3 * b - &6 * a:int,a - b + c:int)`;
    `(&9 * a:int,&3 * b - &12 * a:int,&4 * a - &2 * b + c:int)`]
   HK3_CARD_RESTRICT_4) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[HK3_DIVISIBLE; HK3_DIVIDES_3; HK3_ROOTS_MOD3]);;

(* ------------------------------------------------------------------------- *)
(* The fibre over the class of 3 q0: for a set R of representatives of the   *)
(* classes, the pairs (q,n) of a form q of R and a neighbour n of q that is  *)
(* equivalent to 3 q0 correspond, by transposition, to the neighbours of q0  *)
(* that are divisible by 3.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE3_FORMS_IMPRIMITIVE_COUNT = prove
 (`!M d b0 R a0 b1 c0.
        4 divides M /\ coprime(M,3) /\ squarefree d /\ (d == 3) (mod 4) /\
        R SUBSET heegner_forms M (-- &d) b0 /\
        (!q. q IN heegner_forms M (-- &d) b0
             ==> ?!q'. q' IN R /\
                       ?g. g IN congruence_subgroup_0 M /\
                           q' = form_subst g q) /\
        (a0,b1,c0) IN heegner_forms M (-- &d) b0
        ==> CARD {(q,n) | q IN R /\ n IN hecke3_forms q /\
                          ?x. x IN congruence_subgroup_0 M /\
                              n = form_subst x (&3 * a0,&3 * b1,&3 * c0)} =
            if 3 divides d then 1 else if (d == 2) (mod 3) then 2 else 0`,
  let triple_tac a b c =
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC a THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC b THEN X_GEN_TAC c in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `-- &d:int < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQUAREFREE_IMP_NZ];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `CARD {n0 | n0 IN hecke3_forms (a0,b1,c0) /\
               ?a b c. n0 = (&3 * a,&3 * b,&3 * c)}` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC HK3_DIVISIBLE_COUNT THEN
    UNDISCH_TAC `(a0:int,b1:int,c0:int) IN heegner_forms M (-- &d) b0` THEN
    ASM_SIMP_TAC[IN_HEEGNER_FORMS]] THEN
  MATCH_MP_TAC HK3_CARD_PAIRS_RELATION THEN
  EXISTS_TAC
   `\(q:int#int#int) (n:int#int#int) (n0:int#int#int).
        hk3_transposed M q n (a0,b1,c0) n0` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_RESTRICT; hecke3_forms; FINITE_INSERT; FINITE_EMPTY];
    triple_tac `a:int` `b:int` `c:int` THEN
    X_GEN_TAC `n:int#int#int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?n0. hk3_transposed M (a,b,c) n (a0,b1,c0) n0`
     (X_CHOOSE_TAC `n0:int#int#int`)
    THENL
     [ASM_MESON_TAC[HK3_SUBST_INV; HK3_TRANSPOSED_EXISTS; num_coprime];
      ALL_TAC] THEN
    EXISTS_TAC `n0:int#int#int` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HK3_TRANSPOSED_NEIGHBOURS o
      MATCH_MP HK3_TRANSPOSED_SYM) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HK3_SUBST_3; GSYM EXISTS_PAIR_THM] THEN
    MESON_TAC[];
    X_GEN_TAC `n0:int#int#int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a2:int`; `b2:int`; `c2:int`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL
     [`M:num`; `d:num`; `b0:int`; `(a0:int,b1:int,c0:int)`;
      `a2:int`; `b2:int`; `c2:int`] HECKE3_FORMS_IMPRIMITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(a2:int,b2:int,c2:int)`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    triple_tac `a:int` `b:int` `c:int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL
     [`M:num`; `a0:int`; `b1:int`; `c0:int`;
      `(&3 * a2:int,&3 * b2:int,&3 * c2:int)`;
      `a:int`; `b:int`; `c:int`; `g:int^2^2`] HK3_TRANSPOSED_EXISTS) THEN
    ASM_SMT_TAC[num_coprime; HK3_SUBST_3; HK3_TRANSPOSED_SYM;
      HK3_TRANSPOSED_NEIGHBOURS];
    triple_tac `a:int` `b:int` `c:int` THEN
    X_GEN_TAC `n:int#int#int` THEN
    triple_tac `a':int` `b':int` `c':int` THEN
    ASM_SMT_TAC[HK3_TRANSPOSED_SYM; HK3_SCALED_EQUIVALENT;
      HK3_TRANSPOSED_NEIGHBOURS; HK3_TRANSPOSED_UNIQUE];
    triple_tac `a:int` `b:int` `c:int` THEN
    ASM_SMT_TAC[HK3_TRANSPOSED_UNIQUE]]);;
