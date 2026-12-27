(* ========================================================================= *)
(* Gauss's theorem on the number of representations of a number by three     *)
(* squares, in terms of the class group of an imaginary quadratic field,     *)
(* and the number of representations by Tunnell's form 2 x^2 + y^2 + 8 z^2.  *)
(*                                                                           *)
(* Let n > 1 be squarefree, omega(n) the number of its prime divisors and    *)
(* g(n) = genus_class_number n the number of squares in the ideal class      *)
(* group of Q(sqrt(-n)).                                                     *)
(*                                                                           *)
(* TSC_CLASS_COUNT: for n = 1 (mod 4) the set of the integer vectors         *)
(* (a,b,c) with a^2 + b^2 + c^2 = n has 12 * 2^omega(n) * g(n) elements.     *)
(* THREE_SQUARES_CLASS_COUNT is this statement for n = 1 (mod 8).            *)
(*                                                                           *)
(* TUNNELL_VECTOR_COUNT: for n = 1 (mod 8) the number of integer vectors     *)
(* (x,y,z) with 2 x^2 + y^2 + 8 z^2 = n is 4 * 2^omega(n) * g(n).            *)
(*                                                                           *)
(* The proof is Gauss's, by the forms of the planes orthogonal to the        *)
(* vectors. Forms (a,b,c), a > 0, a c - b^2 = n, and their ideals J(a,b) of  *)
(* Z[sqrt(-n)] are those of Congruent/threesquares_forms.ml.                 *)
(*                                                                           *)
(* - Every integer vector v is a cross product q x r of integer vectors      *)
(*   (TSC_CROSS_EXISTS). If |v|^2 = n, then v is primitive, any two such     *)
(*   pairs differ by a matrix of determinant 1 (TSC_CROSS_BASIS, by          *)
(*   Cramer's rule), and the form (|q|^2, q.r, |r|^2) of the pair has        *)
(*   determinant n. So the ideal class of J(|q|^2, q.r) depends on v only    *)
(*   (TSC_VECTOR_CLASS_EXISTS, TSC_VECTOR_CLASS_UNIQUE): the class of v.     *)
(* - Let (a,b,c) be a form with a prime to n. The triples (w,q,r) of         *)
(*   vectors with |w|^2 = n, w orthogonal to q and r, and the form (a,b,c)   *)
(*   on q, r number 48 * 2^omega(n) if -a is a quadratic residue modulo      *)
(*   every prime of n, and 0 otherwise (TSG_BINARY_COUNT of                  *)
(*   Elliptic/threesquares_gram.ml). In such a triple w is q x r or its      *)
(*   negative (TSC_PARALLEL), and the pairs with a given cross product and   *)
(*   the form (a,b,c) are (q,r) and (-q,-r), as the form has no other proper *)
(*   automorphs (TSC_FIBRE). So the vectors q x r of these triples number    *)
(*   12 * 2^omega(n) or 0 (TSC_REP_COUNT), and they are the vectors of       *)
(*   norm n whose class is the class of J(a,b) (TSC_CLASS_FIBRE), because    *)
(*   forms with ideals in one class are properly equivalent.                 *)
(* - Every ideal class is the class of some J(a,b) with a prime to 2 n. So   *)
(*   each class is the class of 12 * 2^omega(n) vectors of norm n or of      *)
(*   none (TSC_GENUS_FIBRE), and the number of vectors is 12 * 2^omega(n)    *)
(*   times the number of the classes of the first kind                       *)
(*   (TSC_HAS_SIZE_CLASSES). There is such a class, since n is a sum of      *)
(*   three squares (LEGENDRE_THREE_SQUARES of                                *)
(*   Autoformalization/three_squares.ml); and the classes of the first kind  *)
(*   are those whose product with a fixed one of them is a square            *)
(*   (TSC_SQUARE_CLASS), so there are as many of them as squares in the      *)
(*   class group (TSC_GENUS_CARD).                                           *)
(* - For n = 1 (mod 8) exactly one of a, b, c with a^2 + b^2 + c^2 = n is    *)
(*   odd, and the other two are congruent modulo 4 (TSC_SQUARES_MOD_8). The  *)
(*   vectors with a odd are the vectors (y, x + 2 z, x - 2 z) with           *)
(*   2 x^2 + y^2 + 8 z^2 = n, and likewise for b and c; so the vectors of    *)
(*   Tunnell's form are a third of all.                                      *)
(*                                                                           *)
(* Sources: C. F. Gauss, "Disquisitiones Arithmeticae", art. 291 (the        *)
(* number of representations of a number by x^2 + y^2 + z^2); B. A. Venkov,  *)
(* "Elementary Number Theory" (chapter 4: Gauss's theorem on sums of three   *)
(* squares); J. B. Tunnell, "A classical Diophantine problem and modular     *)
(* forms of weight 3/2", Invent. Math. 72 (1983) (the form                   *)
(* 2 x^2 + y^2 + 8 z^2).                                                     *)
(* ========================================================================= *)

needs "Congruent/threesquares_forms.ml";;
needs "Congruent/tunnell.ml";;
needs "Elliptic/threesquares_gram.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Cross products in Z^3, in coordinates. Every integer vector is a cross    *)
(* product. If q x r = s x t = v and v.z = 1, then s and t are integral      *)
(* combinations of q and r by a matrix of determinant 1 (Cramer's rule for   *)
(* the basis q, r, z). A vector w orthogonal to q and r whose norm is that   *)
(* of q x r, not 0, is q x r or its negative. If |q x r|^2 = n > 0 then the  *)
(* form (|q|^2, q.r, |r|^2) is positive of determinant n (Lagrange's         *)
(* identity).                                                                *)
(* ------------------------------------------------------------------------- *)

let TSC_CROSS_EXISTS = prove
 (`!v1 v2 v3:int.
        ?q1 q2 q3 r1 r2 r3:int.
           q2 * r3 - q3 * r2 = v1 /\
           q3 * r1 - q1 * r3 = v2 /\
           q1 * r2 - q2 * r1 = v3`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `v1:int = &0 /\ v2:int = &0` THENL
   [MAP_EVERY EXISTS_TAC
     [`&1:int`; `&0:int`; `&0:int`; `&0:int`; `v3:int`; `&0:int`] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`v1:int`; `v2:int`] INT_GCD_EXISTS) THEN
  REWRITE_TAC[int_divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a1:int`) (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `a2:int`)
   (X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`)))) THEN
  SUBGOAL_THEN `~(g:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`--a2:int`; `a1:int`; `&0:int`; `--(v3 * s):int`; `--(v3 * t):int`;
    `g:int`] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(g:int = &0)`; `g:int = v1 * s + v2 * t`; `v2:int = g * a2`;
    `v1:int = g * a1`] THEN
  CONV_TAC INT_RING);;

let TSC_CRAMER = INT_RING
 `!z1 z2 z3 q1 q2 q3 r1 r2 r3 w1 w2 w3:int.
    (z1 * (q2 * r3 - q3 * r2) + z2 * (q3 * r1 - q1 * r3) +
     z3 * (q1 * r2 - q2 * r1)) * w1 =
    (z1 * (w2 * r3 - w3 * r2) + z2 * (w3 * r1 - w1 * r3) +
     z3 * (w1 * r2 - w2 * r1)) * q1 +
    (z1 * (q2 * w3 - q3 * w2) + z2 * (q3 * w1 - q1 * w3) +
     z3 * (q1 * w2 - q2 * w1)) * r1 +
    (w1 * (q2 * r3 - q3 * r2) + w2 * (q3 * r1 - q1 * r3) +
     w3 * (q1 * r2 - q2 * r1)) * z1 /\
    (z1 * (q2 * r3 - q3 * r2) + z2 * (q3 * r1 - q1 * r3) +
     z3 * (q1 * r2 - q2 * r1)) * w2 =
    (z1 * (w2 * r3 - w3 * r2) + z2 * (w3 * r1 - w1 * r3) +
     z3 * (w1 * r2 - w2 * r1)) * q2 +
    (z1 * (q2 * w3 - q3 * w2) + z2 * (q3 * w1 - q1 * w3) +
     z3 * (q1 * w2 - q2 * w1)) * r2 +
    (w1 * (q2 * r3 - q3 * r2) + w2 * (q3 * r1 - q1 * r3) +
     w3 * (q1 * r2 - q2 * r1)) * z2 /\
    (z1 * (q2 * r3 - q3 * r2) + z2 * (q3 * r1 - q1 * r3) +
     z3 * (q1 * r2 - q2 * r1)) * w3 =
    (z1 * (w2 * r3 - w3 * r2) + z2 * (w3 * r1 - w1 * r3) +
     z3 * (w1 * r2 - w2 * r1)) * q3 +
    (z1 * (q2 * w3 - q3 * w2) + z2 * (q3 * w1 - q1 * w3) +
     z3 * (q1 * w2 - q2 * w1)) * r3 +
    (w1 * (q2 * r3 - q3 * r2) + w2 * (q3 * r1 - q1 * r3) +
     w3 * (q1 * r2 - q2 * r1)) * z3`;;

let TSC_CROSS_BASIS = prove
 (`!v1 v2 v3 z1 z2 z3 q1 q2 q3 r1 r2 r3 s1 s2 s3 t1 t2 t3:int.
        v1 * z1 + v2 * z2 + v3 * z3 = &1 /\
        q2 * r3 - q3 * r2 = v1 /\
        q3 * r1 - q1 * r3 = v2 /\
        q1 * r2 - q2 * r1 = v3 /\
        s2 * t3 - s3 * t2 = v1 /\
        s3 * t1 - s1 * t3 = v2 /\
        s1 * t2 - s2 * t1 = v3
        ==> ?k11 k12 k21 k22:int.
                k11 * k22 - k12 * k21 = &1 /\
                s1 = k11 * q1 + k12 * r1 /\
                s2 = k11 * q2 + k12 * r2 /\
                s3 = k11 * q3 + k12 * r3 /\
                t1 = k21 * q1 + k22 * r1 /\
                t2 = k21 * q2 + k22 * r2 /\
                t3 = k21 * q3 + k22 * r3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`z1 * (s2 * r3 - s3 * r2) + z2 * (s3 * r1 - s1 * r3) +
     z3 * (s1 * r2 - s2 * r1):int`;
    `z1 * (q2 * s3 - q3 * s2) + z2 * (q3 * s1 - q1 * s3) +
     z3 * (q1 * s2 - q2 * s1):int`;
    `z1 * (t2 * r3 - t3 * r2) + z2 * (t3 * r1 - t1 * r3) +
     z3 * (t1 * r2 - t2 * r1):int`;
    `z1 * (q2 * t3 - q3 * t2) + z2 * (q3 * t1 - q1 * t3) +
     z3 * (q1 * t2 - q2 * t1):int`] THEN
  MP_TAC(SPECL
   [`z1:int`; `z2:int`; `z3:int`; `q1:int`; `q2:int`; `q3:int`;
    `r1:int`; `r2:int`; `r3:int`; `s1:int`; `s2:int`; `s3:int`]
   TSC_CRAMER) THEN
  MP_TAC(SPECL
   [`z1:int`; `z2:int`; `z3:int`; `q1:int`; `q2:int`; `q3:int`;
    `r1:int`; `r2:int`; `r3:int`; `t1:int`; `t2:int`; `t3:int`]
   TSC_CRAMER) THEN
  SUBGOAL_THEN
   `z1 * (q2 * r3 - q3 * r2) + z2 * (q3 * r1 - q1 * r3) +
    z3 * (q1 * r2 - q2 * r1):int = &1 /\
    z1 * (s2 * t3 - s3 * t2) + z2 * (s3 * t1 - s1 * t3) +
    z3 * (s1 * t2 - s2 * t1):int = &1 /\
    s1 * (q2 * r3 - q3 * r2) + s2 * (q3 * r1 - q1 * r3) +
    s3 * (q1 * r2 - q2 * r1):int = &0 /\
    t1 * (q2 * r3 - q3 * r2) + t2 * (q3 * r1 - q1 * r3) +
    t3 * (q1 * r2 - q2 * r1):int = &0`
   (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "D" th) THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_ADD_RID] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "D" MP_TAC THEN CONV_TAC INT_RING);;

let TSC_PARALLEL = prove
 (`!n v1 v2 v3 q1 q2 q3 r1 r2 r3:int.
        ~(n = &0) /\
        v1 pow 2 + v2 pow 2 + v3 pow 2 = n /\
        (q2 * r3 - q3 * r2) pow 2 + (q3 * r1 - q1 * r3) pow 2 +
        (q1 * r2 - q2 * r1) pow 2 = n /\
        v1 * q1 + v2 * q2 + v3 * q3 = &0 /\
        v1 * r1 + v2 * r2 + v3 * r3 = &0
        ==> v1 = q2 * r3 - q3 * r2 /\
            v2 = q3 * r1 - q1 * r3 /\
            v3 = q1 * r2 - q2 * r1 \/
            v1 = --(q2 * r3 - q3 * r2) /\
            v2 = --(q3 * r1 - q1 * r3) /\
            v3 = --(q1 * r2 - q2 * r1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `w1:int = q2 * r3 - q3 * r2` THEN
  ABBREV_TAC `w2:int = q3 * r1 - q1 * r3` THEN
  ABBREV_TAC `w3:int = q1 * r2 - q2 * r1` THEN
  SUBGOAL_THEN
   `v2 * w3 - v3 * w2:int = &0 /\ v3 * w1 - v1 * w3:int = &0 /\
    v1 * w2 - v2 * w1:int = &0`
   (LABEL_TAC "P") THENL
   [MAP_EVERY EXPAND_TAC ["w1"; "w2"; "w3"] THEN
    MAP_EVERY UNDISCH_TAC
     [`v1 * q1 + v2 * q2 + v3 * q3:int = &0`;
      `v1 * r1 + v2 * r2 + v3 * r3:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v1 * w1 + v2 * w2 + v3 * w3 - n) *
    (v1 * w1 + v2 * w2 + v3 * w3 + n):int = &0`
  MP_TAC THENL
   [USE_THEN "P" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(v1:int) pow 2 + v2 pow 2 + v3 pow 2 = n`;
      `(w1:int) pow 2 + w2 pow 2 + w3 pow 2 = n`] THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[INT_ENTIRE]] THEN
  STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  USE_THEN "P" MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(w1:int) pow 2 + w2 pow 2 + w3 pow 2 = n`; `~(n:int = &0)`] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let TSC_GRAM_FORM = prove
 (`!n v1 v2 v3 q1 q2 q3 r1 r2 r3:int.
        &0 < n /\
        v1 pow 2 + v2 pow 2 + v3 pow 2 = n /\
        q2 * r3 - q3 * r2 = v1 /\
        q3 * r1 - q1 * r3 = v2 /\
        q1 * r2 - q2 * r1 = v3
        ==> &0 < q1 pow 2 + q2 pow 2 + q3 pow 2 /\
            (q1 pow 2 + q2 pow 2 + q3 pow 2) *
            (r1 pow 2 + r2 pow 2 + r3 pow 2) -
            (q1 * r1 + q2 * r2 + q3 * r3) pow 2 = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    DISCH_TAC] THEN
  MATCH_MP_TAC(INT_ARITH `&0:int <= x /\ ~(x = &0) ==> &0 < x`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INT_LE_POW_2];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPEC `q1 * r1 + q2 * r2 + q3 * r3:int` INT_LE_POW_2) THEN
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Four counting lemmas. A map with all fibres of size k; a relation that    *)
(* assigns to each element of s exactly one class in t, with m elements of   *)
(* s or none for each class; the translates of a subset of a finite group;   *)
(* three injective maps with disjoint images.                                *)
(* ------------------------------------------------------------------------- *)

let TSC_HAS_SIZE_FIBRES = prove
 (`!(f:A->B) s t k m.
        s HAS_SIZE (k * m) /\ ~(k = 0) /\ IMAGE f s = t /\
        (!y. y IN t ==> {x | x IN s /\ f x = y} HAS_SIZE k)
        ==> t HAS_SIZE m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[FINITE_IMAGE]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `\x:A. 1`; `s:A->bool`; `t:B->bool`]
    NSUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET_REFL; GSYM CARD_EQ_NSUM] THEN
  ASM_SMT_TAC[NSUM_CONST; EQ_MULT_LCANCEL]);;

let TSC_HAS_SIZE_CLASSES = prove
 (`!(R:A->B->bool) s t m P.
        FINITE t /\
        (!x. x IN s ==> ?y. y IN t /\ R x y) /\
        (!x y y'. x IN s /\ y IN t /\ y' IN t /\ R x y /\ R x y'
                  ==> y = y') /\
        (!y. y IN t
             ==> {x | x IN s /\ R x y} HAS_SIZE (if P y then m else 0))
        ==> s HAS_SIZE (m * CARD {y | y IN t /\ P y})`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f = \x:A. @y:B. y IN t /\ R x y` THEN
  SUBGOAL_THEN
   `!x:A. x IN s ==> (f x:B) IN t /\ R x (f x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN t ==> {x:A | x IN s /\ f x = y} = {x | x IN s /\ R x y}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\y:B. {x:A | x IN s /\ R x y}) t)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE] THEN
      ASM_MESON_TAC[HAS_SIZE];
      ASM_SIMP_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MP_TAC(ISPECL [`f:A->B`; `\x:A. 1`; `s:A->bool`; `t:B->bool`]
    NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS `nsum t (\y:B. if P y then m else 0)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_EQ; HAS_SIZE; CARD_EQ_NSUM];
    ASM_SIMP_TAC[GSYM NSUM_RESTRICT_SET; NSUM_CONST; FINITE_RESTRICT] THEN
    MATCH_ACCEPT_TAC MULT_SYM]);;

let TSC_GROUP_TRANSLATE_CARD = prove
 (`!(G:A group) s x.
        FINITE(group_carrier G) /\ s SUBSET group_carrier G /\
        x IN group_carrier G
        ==> CARD {y | y IN group_carrier G /\ group_mul G y x IN s} = CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier G /\ group_mul G y x IN s} =
    IMAGE (\z:A. group_mul G z (group_inv G x)) s`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID;
      GROUP_MUL_LINV; GROUP_MUL];
    ASM_SMT_TAC[CARD_IMAGE_INJ; GROUP_MUL_RCANCEL; GROUP_INV;
      FINITE_SUBSET]]);;

let TSC_CARD_THREE_IMAGES = prove
 (`!(f:A->B) g h s.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
        (!x y. x IN s /\ y IN s /\ h x = h y ==> x = y) /\
        (!x y. x IN s /\ y IN s
               ==> ~(f x = g y) /\ ~(f x = h y) /\ ~(g x = h y))
        ==> CARD(IMAGE f s UNION IMAGE g s UNION IMAGE h s) = 3 * CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (f:A->B) s`; `IMAGE (g:A->B) s UNION IMAGE h s`]
    CARD_UNION) THEN
  MP_TAC(ISPECL [`IMAGE (g:A->B) s`; `IMAGE (h:A->B) s`] CARD_UNION) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The vectors v = q x r for pairs (q,r) with a given form (a,b,c), a prime  *)
(* to n. The triples (w,s,t) with Gram matrix diag(n) + (a,b; b,c) and       *)
(* s x t = v are the four triples (v or -v, (q,r) or (-q,-r)); so the        *)
(* number of these vectors is a quarter of the number of the triples.        *)
(* ------------------------------------------------------------------------- *)

let TSC_FIBRE = prove
 (`!n a b c v1 v2 v3 q1 q2 q3 r1 r2 r3 w1 w2 w3 s1 s2 s3 t1 t2 t3:int.
        squarefree n /\ (n == 1) (mod 4) /\ 1 < n /\
        &0 < a /\ a * c - b pow 2 = &n /\
        q2 * r3 - q3 * r2 = v1 /\
        q3 * r1 - q1 * r3 = v2 /\
        q1 * r2 - q2 * r1 = v3 /\
        q1 pow 2 + q2 pow 2 + q3 pow 2 = a /\
        q1 * r1 + q2 * r2 + q3 * r3 = b /\
        r1 pow 2 + r2 pow 2 + r3 pow 2 = c
        ==> ((w1 pow 2 + w2 pow 2 + w3 pow 2 = &n /\
              s1 pow 2 + s2 pow 2 + s3 pow 2 = a /\
              t1 pow 2 + t2 pow 2 + t3 pow 2 = c /\
              w1 * s1 + w2 * s2 + w3 * s3 = &0 /\
              w1 * t1 + w2 * t2 + w3 * t3 = &0 /\
              s1 * t1 + s2 * t2 + s3 * t3 = b) /\
             s2 * t3 - s3 * t2 = v1 /\
             s3 * t1 - s1 * t3 = v2 /\
             s1 * t2 - s2 * t1 = v3 <=>
             (w1 = v1 /\ w2 = v2 /\ w3 = v3 \/
              w1 = --v1 /\ w2 = --v2 /\ w3 = --v3) /\
             (s1 = q1 /\ s2 = q2 /\ s3 = q3 /\
              t1 = r1 /\ t2 = r2 /\ t3 = r3 \/
              s1 = --q1 /\ s2 = --q2 /\ s3 = --q3 /\
              t1 = --r1 /\ t2 = --r2 /\ t3 = --r3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v1:int) pow 2 + v2 pow 2 + v3 pow 2 = &n` ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TSC_PARALLEL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TSG_PRIMITIVE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TSC_CROSS_BASIS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  MP_TAC(SPEC_ALL TSC_FORM_AUTOMORPH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let TSC_REP_COUNT = prove
 (`!n a b c:int.
        squarefree n /\ (n == 1) (mod 4) /\ 1 < n /\
        &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&n)
        ==> {(v1:int,v2:int,v3:int) |
               ?q1 q2 q3 r1 r2 r3:int.
                  q2 * r3 - q3 * r2 = v1 /\
                  q3 * r1 - q1 * r3 = v2 /\
                  q1 * r2 - q2 * r1 = v3 /\
                  q1 pow 2 + q2 pow 2 + q3 pow 2 = a /\
                  q1 * r1 + q2 * r2 + q3 * r3 = b /\
                  r1 pow 2 + r2 pow 2 + r3 pow 2 = c}
            HAS_SIZE
            (if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
             then 12 * 2 EXP CARD {p | prime p /\ p divides n} else 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSG_BINARY_COUNT) THEN ASM_SIMP_TAC[ODD_OF_1MOD4] THEN
  MATCH_MP_TAC(MESON[TSC_HAS_SIZE_FIBRES]
   `(?(f:A->B) k.
        N = k * m /\ ~(k = 0) /\ IMAGE f s = t /\
        (!y. y IN t ==> {x | x IN s /\ f x = y} HAS_SIZE k))
    ==> s HAS_SIZE N ==> t HAS_SIZE m`) THEN
  MAP_EVERY EXISTS_TAC
   [`\(v:int#int#int,(q1:int,q2:int,q3:int),(r1:int,r2:int,r3:int)).
        (q2 * r3 - q3 * r2,q3 * r1 - q1 * r3,q1 * r2 - q2 * r1)`;
    `4`] THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                TSG_IN_TRIPLE; TSG_GRAM_ORTH; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`v1:int`; `v2:int`; `v3:int`] THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`v1:int`; `v2:int`; `v3:int`; `q1:int`; `q2:int`; `q3:int`;
        `r1:int`; `r2:int`; `r3:int`] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TSG_IN_TRIPLE] THEN
  MAP_EVERY X_GEN_TAC [`v1:int`; `v2:int`; `v3:int`] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!t. s = t /\ t HAS_SIZE n ==> (s:A->bool) HAS_SIZE n`) THEN
  EXISTS_TAC
   `{(v1:int,v2:int,v3:int), (--v1,--v2,--v3)} CROSS
    {((q1:int,q2:int,q3:int),(r1:int,r2:int,r3:int)),
     ((--q1,--q2,--q3),(--r1,--r2,--r3))}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                TSG_IN_TRIPLE; IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; TSG_GRAM_ORTH;
                  GSYM CONJ_ASSOC] THEN
    MAP_EVERY X_GEN_TAC
     [`w1:int`; `w2:int`; `w3:int`; `s1:int`; `s2:int`; `s3:int`;
      `t1:int`; `t2:int`; `t3:int`] THEN
    MP_TAC(SPEC_ALL TSC_FIBRE) THEN
    ASM_REWRITE_TAC[GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `4 = 2 * 2`] THEN
  MATCH_MP_TAC HAS_SIZE_CROSS THEN CONJ_TAC THEN
  CONV_TAC HAS_SIZE_CONV THENL
   [MAP_EVERY EXISTS_TAC
     [`(v1:int,v2:int,v3:int)`; `(--v1:int,--v2:int,--v3:int)`];
    MAP_EVERY EXISTS_TAC
     [`((q1:int,q2:int,q3:int),(r1:int,r2:int,r3:int))`;
      `((--q1:int,--q2:int,--q3:int),(--r1:int,--r2:int,--r3:int))`]] THEN
  REWRITE_TAC[PAIR_EQ; INT_ARITH `x:int = --x <=> x = &0`] THEN
  STRIP_TAC THEN
  (SUBGOAL_THEN `&n:int = &0` MP_TAC THENL
    [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
     CONV_TAC INT_RING;
     REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The class of a vector v of norm n: the ideal class of J(|q|^2, q.r) for   *)
(* any pair with q x r = v. The vectors of a given class are the vectors     *)
(* representing a given form with its ideal in that class; so they number    *)
(* 12 * 2^omega(n) or 0, according as some (and then every) form with a      *)
(* prime to 2 n and ideal in the class has -a a quadratic residue at every   *)
(* prime of n.                                                               *)
(* ------------------------------------------------------------------------- *)

let TSC_VECTOR_CLASS_EXISTS = prove
 (`!n v1 v2 v3:int.
        squarefree n /\ (n == 1) (mod 4) /\
        v1 pow 2 + v2 pow 2 + v3 pow 2 = &n
        ==> ?q1 q2 q3 r1 r2 r3:int.
                q2 * r3 - q3 * r2 = v1 /\
                q3 * r1 - q1 * r3 = v2 /\
                q1 * r2 - q2 * r1 = v3 /\
                ideal_class (ring_of_integers(imq_field n))
                  (period_lattice
                    (Cx(real_of_int(q1 pow 2 + q2 pow 2 + q3 pow 2)))
                    (Cx(real_of_int(q1 * r1 + q2 * r2 + q3 * r3)) +
                     ii * Cx(sqrt(&n)))) IN
                group_carrier(class_group(ring_of_integers(imq_field n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_CROSS_EXISTS) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[TSC_GRAM_FORM; SQUAREFREE_IMP_NZ; LE_1;
    TSC_FORM_IDEAL; TSC_IMQ_CLAUSES; IDEAL_CLASS_IN_CLASS_GROUP]);;

let TSC_VECTOR_CLASS_UNIQUE = prove
 (`!n v1 v2 v3 q1 q2 q3 r1 r2 r3 s1 s2 s3 t1 t2 t3:int.
        squarefree n /\ (n == 1) (mod 4) /\
        v1 pow 2 + v2 pow 2 + v3 pow 2 = &n /\
        q2 * r3 - q3 * r2 = v1 /\
        q3 * r1 - q1 * r3 = v2 /\
        q1 * r2 - q2 * r1 = v3 /\
        s2 * t3 - s3 * t2 = v1 /\
        s3 * t1 - s1 * t3 = v2 /\
        s1 * t2 - s2 * t1 = v3
        ==> ideal_class (ring_of_integers(imq_field n))
              (period_lattice
                (Cx(real_of_int(s1 pow 2 + s2 pow 2 + s3 pow 2)))
                (Cx(real_of_int(s1 * t1 + s2 * t2 + s3 * t3)) +
                 ii * Cx(sqrt(&n)))) =
            ideal_class (ring_of_integers(imq_field n))
              (period_lattice
                (Cx(real_of_int(q1 pow 2 + q2 pow 2 + q3 pow 2)))
                (Cx(real_of_int(q1 * r1 + q2 * r2 + q3 * r3)) +
                 ii * Cx(sqrt(&n))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`&n:int`; `v1:int`; `v2:int`; `v3:int`; `q1:int`; `q2:int`; `q3:int`;
    `r1:int`; `r2:int`; `r3:int`] TSC_GRAM_FORM) THEN
  MP_TAC(SPECL
   [`&n:int`; `v1:int`; `v2:int`; `v3:int`; `s1:int`; `s2:int`; `s3:int`;
    `t1:int`; `t2:int`; `t3:int`] TSC_GRAM_FORM) THEN
  ASM_SIMP_TAC[INT_OF_NUM_LT; SQUAREFREE_IMP_NZ; LE_1] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSG_PRIMITIVE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TSC_CROSS_BASIS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC TSC_FORM_EQUIV_CLASS THEN
  MAP_EVERY EXISTS_TAC
   [`(r1:int) pow 2 + r2 pow 2 + r3 pow 2`;
    `(t1:int) pow 2 + t2 pow 2 + t3 pow 2`;
    `k11:int`; `k12:int`; `k21:int`; `k22:int`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let TSC_CLASS_FIBRE = prove
 (`!n a b c:int.
        squarefree n /\ (n == 1) (mod 4) /\ 1 < n /\
        &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&n)
        ==> {(v1:int,v2:int,v3:int) |
               v1 pow 2 + v2 pow 2 + v3 pow 2 = &n /\
               ?q1 q2 q3 r1 r2 r3:int.
                  q2 * r3 - q3 * r2 = v1 /\
                  q3 * r1 - q1 * r3 = v2 /\
                  q1 * r2 - q2 * r1 = v3 /\
                  ideal_class (ring_of_integers(imq_field n))
                    (period_lattice
                      (Cx(real_of_int(q1 pow 2 + q2 pow 2 + q3 pow 2)))
                      (Cx(real_of_int(q1 * r1 + q2 * r2 + q3 * r3)) +
                       ii * Cx(sqrt(&n)))) =
                  ideal_class (ring_of_integers(imq_field n))
                    (period_lattice (Cx(real_of_int a))
                       (Cx(real_of_int b) + ii * Cx(sqrt(&n))))}
            HAS_SIZE
            (if !p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1
             then 12 * 2 EXP CARD {p | prime p /\ p divides n} else 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_REP_COUNT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TSG_IN_TRIPLE] THEN
  MAP_EVERY X_GEN_TAC [`v1:int`; `v2:int`; `v3:int`] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`&n:int`; `v1:int`; `v2:int`; `v3:int`; `q1:int`; `q2:int`; `q3:int`;
    `r1:int`; `r2:int`; `r3:int`] TSC_GRAM_FORM) THEN
  ASM_SIMP_TAC[INT_OF_NUM_LT; ARITH_RULE `1 < n ==> 0 < n`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `(q1:int) pow 2 + q2 pow 2 + q3 pow 2`;
    `q1 * r1 + q2 * r2 + q3 * r3:int`;
    `(r1:int) pow 2 + r2 pow 2 + r3 pow 2`;
    `a:int`; `b:int`; `c:int`] TSC_CLASS_FORM_EQUIV) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`s1:int = k11 * q1 + k12 * r1`; `s2:int = k11 * q2 + k12 * r2`;
    `s3:int = k11 * q3 + k12 * r3`; `t1:int = k21 * q1 + k22 * r1`;
    `t2:int = k21 * q2 + k22 * r2`; `t3:int = k21 * q3 + k22 * r3`] THEN
  MAP_EVERY EXISTS_TAC
   [`s1:int`; `s2:int`; `s3:int`; `t1:int`; `t2:int`; `t3:int`] THEN
  SUBGOAL_THEN
   `s2 * t3 - s3 * t2:int = v1 /\
    s3 * t1 - s1 * t3:int = v2 /\
    s1 * t2 - s2 * t1:int = v3 /\
    (s1:int) pow 2 + s2 pow 2 + s3 pow 2 = a /\
    s1 * t1 + s2 * t2 + s3 * t3:int = b`
   (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "st" th) THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"; "s3"; "t1"; "t2"; "t3"] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:int` &&
      not(is_var(rand(concl th)) &&
          mem (fst(dest_var(rand(concl th))))
              ["s1"; "s2"; "s3"; "t1"; "t2"; "t3"])))) THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(a:int = &0)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "st" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(v1:int) pow 2 + v2 pow 2 + v3 pow 2 = &n`;
      `a * c - (b:int) pow 2 = &n`] THEN
    CONV_TAC INT_RING]);;

let TSC_GENUS_FIBRE = prove
 (`!n cl. squarefree n /\ (n == 1) (mod 4) /\ 1 < n /\
          cl IN group_carrier(class_group(ring_of_integers(imq_field n)))
          ==> {(v1:int,v2:int,v3:int) |
                 v1 pow 2 + v2 pow 2 + v3 pow 2 = &n /\
                 ?q1 q2 q3 r1 r2 r3:int.
                    q2 * r3 - q3 * r2 = v1 /\
                    q3 * r1 - q1 * r3 = v2 /\
                    q1 * r2 - q2 * r1 = v3 /\
                    ideal_class (ring_of_integers(imq_field n))
                      (period_lattice
                        (Cx(real_of_int(q1 pow 2 + q2 pow 2 + q3 pow 2)))
                        (Cx(real_of_int(q1 * r1 + q2 * r2 + q3 * r3)) +
                         ii * Cx(sqrt(&n)))) = cl}
              HAS_SIZE
              (if ?a b c:int.
                    &0 < a /\ a * c - b pow 2 = &n /\
                    coprime(a,&2 * &n) /\
                    ideal_class (ring_of_integers(imq_field n))
                      (period_lattice (Cx(real_of_int a))
                         (Cx(real_of_int b) + ii * Cx(sqrt(&n)))) = cl /\
                    (!p. prime p /\ p divides n
                         ==> int_jacobi(--a,&p) = &1)
               then 12 * 2 EXP CARD {p | prime p /\ p divides n} else 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_CLASS_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a0:int`; `b0:int`; `c0:int`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
     (X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPEC_ALL TSC_CLASS_FIBRE);
    FIRST_X_ASSUM(MP_TAC o SPECL [`a0:int`; `b0:int`; `c0:int`] o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `a0:int`; `b0:int`; `c0:int`] TSC_CLASS_FIBRE)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[INTEGER_RULE
   `!a n:int. coprime(a,&2 * n) ==> coprime(a,n)`]);;

(* ------------------------------------------------------------------------- *)
(* The classes of the forms (a,b,c), a prime to 2 n, with -a a quadratic     *)
(* residue at every prime of n: if there is one, they are as many as the     *)
(* squares in the class group, being the classes whose product with it is a  *)
(* square.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TSC_GENUS_CARD = prove
 (`!n a0 b0 c0:int.
        squarefree n /\ (n == 1) (mod 4) /\
        &0 < a0 /\ a0 * c0 - b0 pow 2 = &n /\ coprime(a0,&2 * &n) /\
        (!p. prime p /\ p divides n ==> int_jacobi(--a0,&p) = &1)
        ==> CARD {cl | cl IN group_carrier
                               (class_group(ring_of_integers(imq_field n))) /\
                       ?a b c:int.
                          &0 < a /\ a * c - b pow 2 = &n /\
                          coprime(a,&2 * &n) /\
                          ideal_class (ring_of_integers(imq_field n))
                            (period_lattice (Cx(real_of_int a))
                               (Cx(real_of_int b) + ii * Cx(sqrt(&n)))) =
                          cl /\
                          (!p. prime p /\ p divides n
                               ==> int_jacobi(--a,&p) = &1)} =
            genus_class_number n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TSC_GENUS_CLASS_NUMBER] THEN
  MP_TAC(SPEC `n:num` TSC_IMQ_CLAUSES) THEN
  MP_TAC(SPEC `n:num` IMQ_FIELD) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `cl0 = ideal_class (ring_of_integers(imq_field n))
            (period_lattice (Cx(real_of_int a0))
               (Cx(real_of_int b0) + ii * Cx(sqrt(&n))))` THEN
  ABBREV_TAC `G = class_group(ring_of_integers(imq_field n))` THEN
  SUBGOAL_THEN `(cl0:(complex->bool)->bool) IN group_carrier G`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cl0"; "G"] THEN
    ASM_SIMP_TAC[IDEAL_CLASS_IN_CLASS_GROUP; TSC_FORM_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:((complex->bool)->bool)group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[FINITE_CLASS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:((complex->bool)->bool)group`;
    `{group_pow G (c:(complex->bool)->bool) 2 | c | c IN group_carrier G}`;
    `cl0:(complex->bool)->bool`] TSC_GROUP_TRANSLATE_CARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[SUBSET; FORALL_IN_GSPEC; GROUP_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `cl:(complex->bool)->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(cl:(complex->bool)->bool) IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:int p. prime p /\ p divides n
              ==> int_jacobi(a * a0,&p) = int_jacobi(--a,&p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBST1_TAC(INT_ARITH `a * a0:int = --a * --a0`) THEN
    ASM_SIMP_TAC[INT_JACOBI_LMUL; INT_MUL_RID];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[TSC_SQUARE_CLASS];
    ASM_SMT_TAC[TSC_CLASS_FORM; TSC_SQUARE_CLASS]]);;

(* ------------------------------------------------------------------------- *)
(* Gauss's theorem for squarefree n = 1 (mod 4), n > 1.                      *)
(* ------------------------------------------------------------------------- *)

let TSC_THREE_SQUARES_EXISTS = prove
 (`!n. (n == 1) (mod 4)
       ==> ?x y z:int. x pow 2 + y pow 2 + z pow 2 = &n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` LEGENDRE_THREE_SQUARES) THEN
  MATCH_MP_TAC(TAUT `~q /\ (p ==> r) ==> (p <=> ~q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `m:num`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[CONG] THEN
    STRUCT_CASES_TAC(SPEC `e:num` num_CASES) THENL
     [REWRITE_TAC[EXP; MULT_CLAUSES] THEN
      SUBST1_TAC(ARITH_RULE `8 * m + 7 = (2 * m + 1) * 4 + 3`) THEN
      REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[EXP; GSYM MULT_ASSOC; MOD_MULT] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ASM_SMT_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD]]);;

let TSC_CLASS_COUNT = prove
 (`!n. squarefree n /\ (n == 1) (mod 4) /\ 1 < n
       ==> {(v1:int,v2:int,v3:int) | v1 pow 2 + v2 pow 2 + v3 pow 2 = &n}
           HAS_SIZE
           (12 * 2 EXP CARD {p | prime p /\ p divides n} *
            genus_class_number n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(v:int#int#int) (cl:(complex->bool)->bool).
        ?q1 q2 q3 r1 r2 r3:int.
           q2 * r3 - q3 * r2 = FST v /\
           q3 * r1 - q1 * r3 = FST(SND v) /\
           q1 * r2 - q2 * r1 = SND(SND v) /\
           ideal_class (ring_of_integers(imq_field n))
             (period_lattice
               (Cx(real_of_int(q1 pow 2 + q2 pow 2 + q3 pow 2)))
               (Cx(real_of_int(q1 * r1 + q2 * r2 + q3 * r3)) +
                ii * Cx(sqrt(&n)))) = cl`;
    `{(v1:int,v2:int,v3:int) | v1 pow 2 + v2 pow 2 + v3 pow 2 = &n}`;
    `group_carrier(class_group(ring_of_integers(imq_field n)))`;
    `12 * 2 EXP CARD {p | prime p /\ p divides n}`;
    `\cl:(complex->bool)->bool.
        ?a b c:int.
           &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&2 * &n) /\
           ideal_class (ring_of_integers(imq_field n))
             (period_lattice (Cx(real_of_int a))
                (Cx(real_of_int b) + ii * Cx(sqrt(&n)))) = cl /\
           (!p. prime p /\ p divides n ==> int_jacobi(--a,&p) = &1)`]
   TSC_HAS_SIZE_CLASSES) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b /\ c /\ d) /\ (b /\ d ==> (p ==> q))
    ==> (a /\ b /\ c /\ d ==> p) ==> q`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CLASS_GROUP; IMQ_FIELD; FORALL_PAIR_THM;
      TSG_IN_TRIPLE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TSC_VECTOR_CLASS_EXISTS];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
      REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN
      REPLICATE_TAC 3 DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MAP_EVERY X_GEN_TAC
       [`s1:int`; `s2:int`; `s3:int`; `t1:int`; `t2:int`; `t3:int`] THEN
      REPLICATE_TAC 3 DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TSC_VECTOR_CLASS_UNIQUE THEN
      ASM_MESON_TAC[];
      X_GEN_TAC `cl:(complex->bool)->bool` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL TSC_GENUS_FIBRE) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; TSG_IN_TRIPLE]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` TSC_THREE_SQUARES_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x0:int`; `y0:int`; `z0:int`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `(x0:int,y0:int,z0:int)`) THEN
  REWRITE_TAC[TSG_IN_TRIPLE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cl0:(complex->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `cl0:(complex->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ASM_SMT_TAC[TSC_GENUS_CARD];
    REWRITE_TAC[HAS_SIZE_0] THEN
    DISCH_THEN(MP_TAC o SPEC `(x0:int,y0:int,z0:int)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_SMT_TAC[]]);;

let THREE_SQUARES_CLASS_COUNT = prove
 (`!n. squarefree n /\ (n == 1) (mod 8) /\ 1 < n
       ==> CARD {(a:int,b:int,c:int) | a pow 2 + b pow 2 + c pow 2 = &n} =
           12 * 2 EXP CARD {p | prime p /\ p divides n} *
           genus_class_number n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` TSC_CLASS_COUNT) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(SPECL [`n:num`; `4`; `2`] (NUMBER_RULE
   `!n d e. (n == 1) (mod (d * e)) ==> (n == 1) (mod d)`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tunnell's form. If a^2 + b^2 + c^2 = 1 (mod 8) then one of a, b, c is     *)
(* odd and the other two are even and congruent modulo 4: the square of a    *)
(* is 0, 1, 4, 1 modulo 8 for a = 0, 1, 2, 3 modulo 4. The vectors (a,b,c)   *)
(* of norm n = 1 (mod 8) are the images of the vectors (x,y,z) with          *)
(* 2 x^2 + y^2 + 8 z^2 = n under the three maps (y, x + 2 z, x - 2 z),       *)
(* (x - 2 z, y, x + 2 z) and (x + 2 z, x - 2 z, y), which are injective with *)
(* disjoint images (y is odd and x is even).                                 *)
(* ------------------------------------------------------------------------- *)

let TSC_REM_4 = prove
 (`!a:int. (a pow 2 == (a rem &4) pow 2) (mod &8) /\
           ((a == &1) (mod &2) <=> a rem &4 rem &2 = &1) /\
           ((a == &0) (mod &2) <=> a rem &4 rem &2 = &0) /\
           (a rem &4 = &0 \/ a rem &4 = &1 \/ a rem &4 = &2 \/
            a rem &4 = &3)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`a:int`; `&4:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `a div &4 * (&2 * a div &4 + a rem &4):int` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV o LAND_CONV) [th]) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    MP_TAC(SPECL [`a:int`; `&2:int`; `&2:int`]
     (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    REWRITE_TAC[GSYM INT_REM_EQ] THEN
    MP_TAC(SPECL [`a:int`; `&2:int`; `&2:int`]
     (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ASM_INT_ARITH_TAC]);;

let TSC_SQUARES_MOD_8 = prove
 (`!n a b c:int.
        (n == 1) (mod 8) /\ a pow 2 + b pow 2 + c pow 2 = &n
        ==> (a == &1) (mod &2) /\ (b == &0) (mod &2) /\ (b == c) (mod &4) \/
            (b == &1) (mod &2) /\ (c == &0) (mod &2) /\ (c == a) (mod &4) \/
            (c == &1) (mod &2) /\ (a == &0) (mod &2) /\ (a == b) (mod &4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((a rem &4) pow 2 + (b rem &4) pow 2 + (c rem &4) pow 2 == &1)
    (mod &8)`
  MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x y z x' y' z' m:int.
        (x == x') (mod m) /\ (y == y') (mod m) /\ (z == z') (mod m) /\
        (x + y + z == &1) (mod m)
        ==> (x' + y' + z' == &1) (mod m)`) THEN
    ASM_SMT_TAC[TSC_REM_4];
    ALL_TAC] THEN
  REWRITE_TAC[TSC_REM_4; GSYM INT_REM_EQ] THEN
  MAP_EVERY (fun t ->
    DISJ_CASES_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)
     (last(CONJUNCTS(SPEC t TSC_REM_4))))
   [`a:int`; `b:int`; `c:int`] THEN
  CONV_TAC INT_REDUCE_CONV);;

let TUNNELL_VECTOR_COUNT = prove
 (`!n. squarefree n /\ (n == 1) (mod 8) /\ 1 < n
       ==> CARD {v | tunnell_q0 v = &n} =
           4 * 2 EXP CARD {p | prime p /\ p divides n} *
           genus_class_number n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` THREE_SQUARES_CLASS_COUNT) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE
   `b = 3 * v ==> b = 12 * x ==> v = 4 * x`) THEN
  MP_TAC(ISPECL
   [`\v:int#int#int. FST(SND v),FST v + &2 * SND(SND v),
                     FST v - &2 * SND(SND v)`;
    `\v:int#int#int. FST v - &2 * SND(SND v),FST(SND v),
                     FST v + &2 * SND(SND v)`;
    `\v:int#int#int. FST v + &2 * SND(SND v),FST v - &2 * SND(SND v),
                     FST(SND v)`;
    `{v | tunnell_q0 v = &n}`] TSC_CARD_THREE_IMAGES) THEN
  REWRITE_TAC[TUNNELL_VECTORS_FINITE; FORALL_PAIR_THM; IN_ELIM_THM;
    PAIR_EQ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN INT_ARITH_TAC;
      REPEAT GEN_TAC THEN INT_ARITH_TAC;
      REPEAT GEN_TAC THEN INT_ARITH_TAC;
      MAP_EVERY X_GEN_TAC
       [`x:int`; `y:int`; `z:int`; `x':int`; `y':int`; `z':int`] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL TUNNELL_VECTORS_1_MOD_8) THEN
      MP_TAC(SPECL [`n:num`; `x':int`; `y':int`; `z':int`]
        TUNNELL_VECTORS_1_MOD_8) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      (SUBGOAL_THEN `(&0:int == &1) (mod &2)` MP_TAC THENL
       [MATCH_MP_TAC(INTEGER_RULE
         `!y x m:int. (y == &1) (mod m) /\ (x == &0) (mod m) /\
                      (y == x) (mod m)
                      ==> (&0 == &1) (mod m)`) THEN
        MAP_EVERY EXISTS_TAC [`y:int`; `x':int`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[INTEGER_RULE
           `!x z m:int. (x - m * z == x) (mod m) /\
                        (x + m * z == x) (mod m)`]];
        REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV])];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; TSG_IN_TRIPLE; IN_UNION; IN_IMAGE;
              EXISTS_PAIR_THM; PAIR_EQ;
              tunnell_q0] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC_ALL TSC_SQUARES_MOD_8) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `d:int` o GEN_REWRITE_RULE I [int_congruent] o
      check ((=) `&4:int` o rand o rand o concl)) THENL
     [DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC [`c + &2 * d:int`; `a:int`; `d:int`];
      DISJ2_TAC THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC [`a + &2 * d:int`; `b:int`; `d:int`];
      DISJ2_TAC THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`b + &2 * d:int`; `c:int`; `d:int`]] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;
