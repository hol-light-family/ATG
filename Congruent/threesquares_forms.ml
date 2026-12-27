(* ========================================================================= *)
(* Positive binary quadratic forms of determinant n and the ideals of        *)
(* Z[sqrt(-n)], for squarefree n = 1 (mod 4).                                *)
(*                                                                           *)
(* Let n be squarefree, n = 1 (mod 4), and let O = Z + Z sqrt(-n) be the     *)
(* ring of integers of the field Q(sqrt(-n)) = imq_field n inside the        *)
(* complex numbers (TSC_BASE). A form is a triple (a,b,c) of integers with   *)
(* a > 0 and a c - b^2 = n; it stands for a x^2 + 2 b x y + c y^2. Its       *)
(* ideal is the lattice                                                      *)
(*                                                                           *)
(*    J(a,b) = Z a + Z (b + sqrt(-n))                                        *)
(*           = period_lattice (Cx a) (Cx b + ii * Cx(sqrt n)),               *)
(*                                                                           *)
(* a nonzero ideal of O of norm a (TSC_FORM_IDEAL), on which the norm of     *)
(* x a + y (b + sqrt(-n)) is a (a x^2 + 2 b x y + c y^2).                    *)
(*                                                                           *)
(* - The ideals of two forms lie in one ideal class exactly if the forms     *)
(*   are properly equivalent: a' = a p^2 + 2 b p q + c q^2 and               *)
(*   b' = a p r + b (p s + q r) + c q s for integers p, q, r, s with         *)
(*   p s - q r = 1 (TSC_FORM_EQUIV_CLASS, TSC_CLASS_FORM_EQUIV). For         *)
(*   J(a',b') = t J(a,b) means that t a, t (b + sqrt(-n)) is a basis of      *)
(*   J(a',b'), and a basis of the right orientation is the image of the      *)
(*   given one under a matrix of determinant 1.                              *)
(* - Every ideal class is the class of J(a,b) for a form with a prime to     *)
(*   2 n (TSC_CLASS_FORM): the class contains an ideal j of norm prime to    *)
(*   2 n, and j = e J(a,b) with a e^2 the norm of j, by the Hermite basis    *)
(*   of the lattice j in O.                                                  *)
(* - For n > 1 a form has no proper automorphs but 1 and -1                  *)
(*   (TSC_FORM_AUTOMORPH): an automorph is a multiplier u + v sqrt(-n) of    *)
(*   J(a,b) with u^2 + n v^2 = 1.                                            *)
(* - For forms with a and a' prime to 2 n, the product of the classes of     *)
(*   J(a,b) and J(a',b') is a square in the class group exactly if a a' is   *)
(*   a quadratic residue modulo every prime of n (TSC_SQUARE_CLASS): the     *)
(*   product has norm a a', and the class of an ideal is a square exactly    *)
(*   if its norm is a norm from the field (the principal genus theorem,      *)
(*   IMAGINARY_QUADRATIC_SQUARE_CLASS of ANT/quadratic_genus.ml), which for  *)
(*   a norm prime to 2 n is decided by the residues at the primes of n       *)
(*   (TSC_NORM_RESIDUE, and PGT_RESIDUES_IMP_NORM of Elliptic/genustheory.ml *)
(*   by Legendre's theorem).                                                 *)
(* - genus_class_number n, which is defined with the model                   *)
(*   quadratic_ring rational_field (&0,-- &n) of the field, is the number of *)
(*   squares in the class group of O (TSC_GENUS_CLASS_NUMBER): an            *)
(*   isomorphism of Dedekind domains induces an isomorphism of their class   *)
(*   groups (TSC_CLASS_GROUP_ISOMORPHISM).                                   *)
(*                                                                           *)
(* Sources: C. F. Gauss, "Disquisitiones Arithmeticae", sect. V (forms,      *)
(* proper equivalence, genera); D. A. Cox, "Primes of the form x^2 + n y^2"  *)
(* (section 7: ideals of orders and classes of forms); H. Cohen, "A Course   *)
(* in Computational Algebraic Number Theory" (section 5.2: ideals and        *)
(* quadratic forms).                                                         *)
(* ========================================================================= *)

needs "Congruent/imqproper.ml";;
needs "Elliptic/genustheory.ml";;
needs "Congruent/tunnell.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of Dedekind domains induces an isomorphism of the class    *)
(* groups, which maps squares to squares. So the number of squares in the    *)
(* class group of the ring of integers of Q(sqrt(-n)) can be counted in any  *)
(* model of the field: genus_class_number n is that number for imq_field n.  *)
(* ------------------------------------------------------------------------- *)

let TSC_IDEAL_ISOMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) (h:A->B) j.
        ring_isomorphism(r,s) h /\ ring_ideal r j /\ ~(j = {ring_0 r})
        ==> ring_ideal s (IMAGE h j) /\ ~(IMAGE h j = {ring_0 s})`,
  ASM_SMT_TAC[IN_IDEAL_CLASS_ISOMORPHIC_IMAGE; IDEAL_CLASS_REFL;
    IN_IDEAL_CLASS]);;

let TSC_CLASS_GROUP_ISOMORPHISM_LEMMA_1 = prove
 (`!(r:A ring) (s:B ring) (h:A->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) h
        ==> ?f. group_homomorphism(class_group r,class_group s) f /\
                !j. ring_ideal r j /\ ~(j = {ring_0 r})
                    ==> f(ideal_class r j) = ideal_class s (IMAGE h j)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CLASS_GROUP_HOMOMORPHISM_IDEAL_MAP THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TSC_IDEAL_ISOMORPHIC_IMAGE];
    ASM_SMT_TAC[IDEAL_PROD_EPIMORPHIC_IMAGE; RING_IDEAL_IMP_SUBSET];
    ASM_SMT_TAC[IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE; SING_SUBSET;
      IMAGE_CLAUSES; PRINCIPAL_IDEAL_IDEAL_GENERATED_SING]]);;

let TSC_CLASS_GROUP_ISOMORPHISM = prove
 (`!(r:A ring) (s:B ring) (h:A->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_isomorphism(r,s) h
        ==> ?f. group_isomorphism(class_group r,class_group s) f /\
                !j. ring_ideal r j /\ ~(j = {ring_0 r})
                    ==> f(ideal_class r j) = ideal_class s (IMAGE h j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:B->A` MP_TAC o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_CLASS_GROUP_ISOMORPHISM_LEMMA_1) THEN
  MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `g:B->A`]
         TSC_CLASS_GROUP_ISOMORPHISM_LEMMA_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':((B->bool)->bool)->((A->bool)->bool)`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:((A->bool)->bool)->((B->bool)->bool)` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `f':((B->bool)->bool)->((A->bool)->bool)` THEN
  ASM_SIMP_TAC[group_isomorphisms; CONJUNCT1 CLASS_GROUP; ideal_classes;
    FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TSC_IDEAL_ISOMORPHIC_IMAGE] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    X_GEN_TAC `j:B->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TSC_IDEAL_ISOMORPHIC_IMAGE] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[]]);;

let TSC_GROUP_SQUARES_CARD = prove
 (`!(G:A group) (H:B group) f.
        group_isomorphism(G,H) f /\ FINITE(group_carrier G)
        ==> CARD {group_pow H d 2 | d | d IN group_carrier H} =
            CARD {group_pow G c 2 | c | c IN group_carrier G}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{group_pow H d 2 | d | d IN group_carrier H} =
    IMAGE (f:A->B) {group_pow G c 2 | c | c IN group_carrier G}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_POW];
      ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE]]]);;

let TSC_GENUS_CLASS_NUMBER = prove
 (`!n. squarefree n
       ==> genus_class_number n =
           CARD {group_pow (class_group(ring_of_integers(imq_field n))) c 2 |
                 c |
                 c IN group_carrier
                        (class_group(ring_of_integers(imq_field n)))}`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[genus_class_number] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RDI_MODEL_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IMQ_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QGN_NEG_SQUAREFREE) THEN
  MP_TAC(ISPECL
   [`quadratic_ring rational_field (&0:real,--(&n:real))`;
    `imq_field n`; `-- &n:int`] QUADRATIC_FIELD_UNIQUE) THEN
  ASM_SMT_TAC[isomorphic_ring; RING_ISOMORPHISM_RING_OF_INTEGERS;
    TSC_CLASS_GROUP_ISOMORPHISM; DEDEKIND_RING_OF_INTEGERS;
    TSC_GROUP_SQUARES_CARD; FINITE_CLASS_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The ring of integers of imq_field n for squarefree n = 1 (mod 4): the     *)
(* lattice Z + Z sqrt(-n), with sqrt(-n) = ii * Cx(sqrt n). It is the order  *)
(* of conductor 1 of Congruent/imqorders.ml. The map of the integers into    *)
(* the complex numbers is a ring homomorphism (TSC_CX_INT).                  *)
(* ------------------------------------------------------------------------- *)

let TSC_BASE = prove
 (`!n. squarefree n /\ (n == 1) (mod 4)
       ==> conductor_order (imq_field n) 1 = ring_of_integers(imq_field n) /\
           ring_carrier(ring_of_integers(imq_field n)) =
           period_lattice (Cx(&1)) (ii * Cx(sqrt(&n))) /\
           lattice_basis (Cx(&1)) (ii * Cx(sqrt(&n))) /\
           ~(Im(ii * Cx(sqrt(&n))) = &0) /\
           (ii * Cx(sqrt(&n))) pow 2 = --Cx(&n) /\
           &0 < sqrt(&n)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((n == 3) (mod 4))` ASSUME_TAC THENL
   [ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LT; SQUAREFREE_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IMQ_ORDER_MAXIMAL; IMQO_INTEGERS; lattice_basis; CX_INJ;
    REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_DIV_1; IM_MUL_II; RE_CX; REAL_LT_IMP_NZ;
    COMPLEX_POW_MUL; COMPLEX_POW_II_2; GSYM CX_POW; SQRT_POW_2; REAL_POS] THEN
  CONV_TAC COMPLEX_RING);;

let TSC_IMQ_CLAUSES = prove
 (`!n. squarefree n
       ==> integral_domain(ring_of_integers(imq_field n)) /\
           dedekind_domain(ring_of_integers(imq_field n)) /\
           ring_0 (ring_of_integers(imq_field n)) = Cx(&0) /\
           ring_0 (imq_field n) = Cx(&0)`,
  ASM_SMT_TAC[IMQ_FIELD; DEDEKIND_RING_OF_INTEGERS;
    DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_OF_INTEGERS; IMQO_FIELD_CLAUSES]);;

let TSC_CX_INT = prove
 (`(!x y. Cx(real_of_int(x + y)) = Cx(real_of_int x) + Cx(real_of_int y)) /\
   (!x y. Cx(real_of_int(x - y)) = Cx(real_of_int x) - Cx(real_of_int y)) /\
   (!x y. Cx(real_of_int(x * y)) = Cx(real_of_int x) * Cx(real_of_int y)) /\
   (!x. Cx(real_of_int(--x)) = --Cx(real_of_int x)) /\
   (!x k. Cx(real_of_int(x pow k)) = Cx(real_of_int x) pow k) /\
   (!k. Cx(real_of_int(&k)) = Cx(&k))`,
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_neg_th; int_pow_th;
              int_of_num_th; CX_ADD; CX_SUB; CX_MUL; CX_NEG; CX_POW]);;

(* ------------------------------------------------------------------------- *)
(* The ideal J(a,b) = Z a + Z (b + sqrt(-n)) of a form (a,b,c): sqrt(-n)     *)
(* maps a to -b a + a (b + sqrt(-n)) and b + sqrt(-n) to                     *)
(* -c a + b (b + sqrt(-n)), and the index of J(a,b) in Z + Z sqrt(-n) is a.  *)
(* ------------------------------------------------------------------------- *)

let TSC_FORM_BASIS = prove
 (`!n a b:int.
        squarefree n /\ (n == 1) (mod 4) /\ &0 < a
        ==> lattice_basis (Cx(real_of_int a))
                          (Cx(real_of_int b) + ii * Cx(sqrt(&n)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LATTICE_BASIS_EQ_IM_CNJ; CNJ_CX; IM_MUL_CX; IM_ADD; IM_CX;
              IM_II; REAL_ADD_LID; REAL_MUL_LID; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  ASM_SMT_TAC[TSC_BASE]);;

let TSC_FORM_IDEAL = prove
 (`!n a b c:int.
        squarefree n /\ (n == 1) (mod 4) /\ &0 < a /\ a * c - b pow 2 = &n
        ==> ring_ideal (ring_of_integers(imq_field n))
              (period_lattice (Cx(real_of_int a))
                              (Cx(real_of_int b) + ii * Cx(sqrt(&n)))) /\
            ~(period_lattice (Cx(real_of_int a))
                             (Cx(real_of_int b) + ii * Cx(sqrt(&n))) =
              {Cx(&0)}) /\
            &(ideal_norm (ring_of_integers(imq_field n))
                (period_lattice (Cx(real_of_int a))
                                (Cx(real_of_int b) + ii * Cx(sqrt(&n))))):int =
            a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` TSC_BASE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ii * Cx(sqrt(&n))` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(real_of_int a) * Cx(real_of_int c) - Cx(real_of_int b) pow 2 =
    Cx(&n)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM TSC_CX_INT]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TSC_FORM_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`n:num`; `1`;
    `period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)`]
   IMQ_ORDER_IDEAL_NORM) THEN
  MP_TAC(SPECL
   [`n:num`; `1`;
    `period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)`]
   IMQ_ORDER_IDEAL_LATTICE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN
   `complex_lattice
     (period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)) /\
    period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X) SUBSET
    period_lattice (Cx(&1)) X /\
    (!x y. x IN period_lattice (Cx(&1)) X /\
           y IN period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)
           ==> x * y IN
               period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[COMPLEX_LATTICE_PERIOD_LATTICE; SUBSET; IN_PERIOD_LATTICE;
      LATTICE_POINT] THEN CONJ_TAC THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`z:complex`; `p:int`; `q:int`] THEN
      DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`p * a + q * b:int`; `q:int`] THEN
      REWRITE_TAC[TSC_CX_INT] THEN CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `k:int` SUBST1_TAC))
       (X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `q:int` SUBST1_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`p * (m - k * b) - q * k * c:int`;
        `p * k * a + q * (m + k * b):int`] THEN
      REWRITE_TAC[TSC_CX_INT] THEN
      MAP_EVERY UNDISCH_TAC
       [`X pow 2 = --Cx(&n)`;
        `Cx(real_of_int a) * Cx(real_of_int c) - Cx(real_of_int b) pow 2 =
         Cx(&n)`] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(SPECL
   [`Cx(&1)`; `X:complex`; `a:int`; `b:int`; `&0:int`; `&1:int`]
   COMPLEX_SUBLATTICE_INDEX) THEN
  ASM_REWRITE_TAC[LATTICE_POINT; TSC_CX_INT; INT_MUL_RID; INT_MUL_RZERO;
                  INT_SUB_RZERO; COMPLEX_MUL_RID; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_RID; COMPLEX_MUL_LID] THEN
  ASM_SMT_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* Properly equivalent forms have ideals in one class, and conversely. With  *)
(* w1 = a, w2 = b + sqrt(-n) and m1 = p w1 + q w2, m2 = r w1 + s w2:         *)
(* a' m2 = (b' + sqrt(-n)) m1, so J(a',b') = (a' / m1) J(a,b). Conversely,   *)
(* if J(a',b') = t J(a,b) then a' = t m1 and b' + sqrt(-n) = t m2 for a      *)
(* matrix of determinant 1 or -1, the equation a' m2 = (b' + sqrt(-n)) m1    *)
(* gives a (p s - q r) a' = (p a + q b)^2 + q^2 n, the determinant is 1      *)
(* because a and a' are positive, and a', b' are as stated.                  *)
(* ------------------------------------------------------------------------- *)

let TSC_FORM_EQUIV_CLASS = prove
 (`!n a b c a' b' c' k11 k12 k21 k22:int.
        squarefree n /\ (n == 1) (mod 4) /\
        &0 < a /\ a * c - b pow 2 = &n /\
        &0 < a' /\ a' * c' - b' pow 2 = &n /\
        k11 * k22 - k12 * k21 = &1 /\
        a * k11 pow 2 + &2 * b * k11 * k12 + c * k12 pow 2 = a' /\
        a * k11 * k21 + b * (k11 * k22 + k12 * k21) + c * k12 * k22 = b'
        ==> ideal_class (ring_of_integers(imq_field n))
              (period_lattice (Cx(real_of_int a'))
                              (Cx(real_of_int b') + ii * Cx(sqrt(&n)))) =
            ideal_class (ring_of_integers(imq_field n))
              (period_lattice (Cx(real_of_int a))
                              (Cx(real_of_int b) + ii * Cx(sqrt(&n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_FORM_IDEAL) THEN
  MP_TAC(SPECL [`n:num`; `a':int`; `b':int`; `c':int`] TSC_FORM_IDEAL) THEN
  MP_TAC(SPEC_ALL TSC_FORM_BASIS) THEN
  MP_TAC(SPEC `n:num` TSC_IMQ_CLAUSES) THEN
  MP_TAC(SPEC `n:num` TSC_BASE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ii * Cx(sqrt(&n))` THEN
  REPLICATE_TAC 5 STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(real_of_int a) * Cx(real_of_int c) - Cx(real_of_int b) pow 2 =
    Cx(&n) /\
    Cx(real_of_int k11) * Cx(real_of_int k22) -
    Cx(real_of_int k12) * Cx(real_of_int k21) = Cx(&1) /\
    Cx(real_of_int a) * Cx(real_of_int k11) pow 2 +
    Cx(&2) * Cx(real_of_int b) * Cx(real_of_int k11) * Cx(real_of_int k12) +
    Cx(real_of_int c) * Cx(real_of_int k12) pow 2 = Cx(real_of_int a') /\
    Cx(real_of_int a) * Cx(real_of_int k11) * Cx(real_of_int k21) +
    Cx(real_of_int b) *
    (Cx(real_of_int k11) * Cx(real_of_int k22) +
     Cx(real_of_int k12) * Cx(real_of_int k21)) +
    Cx(real_of_int c) * Cx(real_of_int k12) * Cx(real_of_int k22) =
    Cx(real_of_int b')`
   (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "cx" th)
  THENL [ASM_REWRITE_TAC[GSYM TSC_CX_INT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`Cx(real_of_int a)`; `Cx(real_of_int b) + X`;
    `k11:int`; `k21:int`; `k12:int`; `k22:int`] CLAT_UNIMODULAR_BASIS) THEN
  ASM_REWRITE_TAC[LATTICE_POINT] THEN
  ANTS_TAC THENL [DISJ1_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `m1 = Cx(real_of_int k11) * Cx(real_of_int a) +
         Cx(real_of_int k12) * (Cx(real_of_int b) + X)` THEN
  ABBREV_TAC
   `m2 = Cx(real_of_int k21) * Cx(real_of_int a) +
         Cx(real_of_int k22) * (Cx(real_of_int b) + X)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP LATTICE_BASIS_NONZERO)
   (SUBST_ALL_TAC o SYM)) THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ] THEN
  MP_TAC(SPECL
   [`n:num`; `1`; `period_lattice m1 m2`;
    `period_lattice (Cx(real_of_int a')) (Cx(real_of_int b') + X)`]
   IMQ_ORDER_IDEAL_CLASS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `Cx(real_of_int a') / m1` THEN
  REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIV_EQ_0; CX_INJ];
    ALL_TAC] THEN
  BINOP_TAC THENL [ASM_SIMP_TAC[COMPLEX_DIV_RMUL]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(m1 = Cx(&0)) /\ a * m2 = b * m1 ==> b = a / m1 * m2`) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["m1"; "m2"] THEN
  USE_THEN "cx" MP_TAC THEN UNDISCH_TAC `X pow 2 = --Cx(&n)` THEN
  CONV_TAC COMPLEX_RING);;

let TSC_CLASS_FORM_EQUIV = prove
 (`!n a b c a' b' c':int.
        squarefree n /\ (n == 1) (mod 4) /\
        &0 < a /\ a * c - b pow 2 = &n /\
        &0 < a' /\ a' * c' - b' pow 2 = &n /\
        ideal_class (ring_of_integers(imq_field n))
          (period_lattice (Cx(real_of_int a'))
                          (Cx(real_of_int b') + ii * Cx(sqrt(&n)))) =
        ideal_class (ring_of_integers(imq_field n))
          (period_lattice (Cx(real_of_int a))
                          (Cx(real_of_int b) + ii * Cx(sqrt(&n))))
        ==> ?k11 k12 k21 k22:int.
                k11 * k22 - k12 * k21 = &1 /\
                a * k11 pow 2 + &2 * b * k11 * k12 + c * k12 pow 2 = a' /\
                a * k11 * k21 + b * (k11 * k22 + k12 * k21) +
                c * k12 * k22 = b'`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC_ALL TSC_FORM_IDEAL) THEN
  MP_TAC(SPECL [`n:num`; `a':int`; `b':int`; `c':int`] TSC_FORM_IDEAL) THEN
  MP_TAC(SPEC_ALL TSC_FORM_BASIS) THEN
  MP_TAC(SPECL [`n:num`; `a':int`; `b':int`] TSC_FORM_BASIS) THEN
  MP_TAC(SPEC `n:num` TSC_IMQ_CLAUSES) THEN
  MP_TAC(SPEC `n:num` TSC_BASE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ii * Cx(sqrt(&n))` THEN
  REPLICATE_TAC 6 STRIP_TAC THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ] THEN
  MP_TAC(SPECL
   [`n:num`; `1`;
    `period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)`;
    `period_lattice (Cx(real_of_int a')) (Cx(real_of_int b') + X)`]
   IMQ_ORDER_IDEAL_CLASS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM PERIOD_LATTICE_SCALE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`c0 * Cx(real_of_int a)`; `c0 * (Cx(real_of_int b) + X)`;
    `Cx(real_of_int a')`; `Cx(real_of_int b') + X`]
   PERIOD_LATTICE_EQ_BASES) THEN
  ASM_SIMP_TAC[LATTICE_BASIS_SCALE; LATTICE_POINT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t11:int`; `t21:int`; `t12:int`; `t22:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B")) THEN
  SUBGOAL_THEN
   `a' * t22 - b' * t12 - (t11 * a + t12 * b):int = &0 /\
    a' * (t21 * a + t22 * b) - b' * (t11 * a + t12 * b) + t12 * &n:int = &0`
   (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "E" th)
  THENL
   [REWRITE_TAC[int_eq; int_of_num_th] THEN
    MATCH_MP_TAC IMQP_INDEPENDENT THEN EXISTS_TAC `X:complex` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[TSC_CX_INT] THEN
    USE_THEN "B" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`X pow 2 = --Cx(&n)`; `~(c0 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * (t11 * t22 - t21 * t12) * a':int =
    (t11 * a + t12 * b) pow 2 + t12 pow 2 * &n`
  MP_TAC THENL
   [USE_THEN "E" MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`t11:int`; `t12:int`; `t21:int`; `t22:int`] THEN
    SUBGOAL_THEN `~(a:int = &0)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "E" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`t11 * t22 - t21 * t12:int = &1`; `a * c - (b:int) pow 2 = &n`] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int`; `a':int`] INT_LT_MUL) THEN
    ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* Every ideal class contains J(a,b) for a form with a prime to 2 n. The     *)
(* class contains an ideal j of norm prime to 2 n; j has a basis a0,         *)
(* b0 + e sqrt(-n) with index a0 e; as sqrt(-n) maps j into itself, e        *)
(* divides a0 and b0, and a0 / e divides (b0 / e)^2 + n.                     *)
(* ------------------------------------------------------------------------- *)

let TSC_CLASS_FORM = prove
 (`!n cl. squarefree n /\ (n == 1) (mod 4) /\
          cl IN group_carrier(class_group(ring_of_integers(imq_field n)))
          ==> ?a b c:int.
                &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&2 * &n) /\
                ideal_class (ring_of_integers(imq_field n))
                  (period_lattice (Cx(real_of_int a))
                     (Cx(real_of_int b) + ii * Cx(sqrt(&n)))) = cl`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`imq_field n`; `cl:(complex->bool)->bool`; `2 * n`]
    GNC_CLASS_REPRESENTATIVE) THEN
  MP_TAC(SPEC `n:num` IMQ_FIELD) THEN
  MP_TAC(SPEC `n:num` TSC_IMQ_CLAUSES) THEN
  MP_TAC(SPEC `n:num` TSC_BASE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ii * Cx(sqrt(&n))` THEN
  REPLICATE_TAC 3 STRIP_TAC THEN
  ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; SQUAREFREE_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`n:num`; `1`; `j:complex->bool`] IMQ_ORDER_IDEAL_NORM) THEN
  MP_TAC(SPECL [`n:num`; `1`; `j:complex->bool`] IMQO_IDEAL_INTEGER) THEN
  MP_TAC(SPECL [`n:num`; `1`; `j:complex->bool`] IMQP_IDEAL) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`Cx(&1)`; `X:complex`; `j:complex->bool`; `m:num`]
    COMPLEX_SUBLATTICE_BASIS) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[complex_sub; COMPLEX_MUL_SYM; PERIOD_LATTICE_BASIS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:num` (X_CHOOSE_THEN `b0:num`
   (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`Cx(&1)`; `X:complex`; `a0:num`; `b0:num`; `e:num`]
    CLAT_INDEX_HERMITE) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "HAS_SIZE"
    with Failure _ -> false)) THEN
  REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  UNDISCH_TAC
   `!x y. x IN period_lattice (Cx(&1)) X /\
          y IN period_lattice (Cx(&a0)) (Cx(&b0) + Cx(&e) * X)
          ==> x * y IN period_lattice (Cx(&a0)) (Cx(&b0) + Cx(&e) * X)` THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`X:complex`; `Cx(&a0)`] th) THEN
    MP_TAC(SPECL [`X:complex`; `Cx(&b0) + Cx(&e) * X`] th)) THEN
  REWRITE_TAC[PERIOD_LATTICE_BASIS] THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p':int`; `q':int`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&a0 - q * &e:int = &0 /\ --(p * &a0 + q * &b0):int = &0) /\
    (&b0 - q' * &e:int = &0 /\
     --(&e * &n) - (p' * &a0 + q' * &b0):int = &0)`
   (fun th -> STRIP_ASSUME_TAC th THEN LABEL_TAC "E" th) THENL
   [REWRITE_TAC[int_eq; int_of_num_th] THEN CONJ_TAC THEN
    MATCH_MP_TAC IMQP_INDEPENDENT THEN EXISTS_TAC `X:complex` THEN
    ASM_REWRITE_TAC[TSC_CX_INT] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:complex`))) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`q:int`; `--p:int`; `--p':int`] THEN
  SUBGOAL_THEN `&0:int < &a0 /\ &0:int < &e /\ ~(&e:int = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0:int`; `q:int`; `&e:int`] INT_LT_RMUL_EQ) THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `q * --p' - (--p:int) pow 2 = &n` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(q:int = &0)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "E" MP_TAC THEN UNDISCH_TAC `~(&e:int = &0)` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `coprime(ideal_norm (ring_of_integers (imq_field n))
               (period_lattice (Cx(&a0)) (Cx(&b0) + Cx(&e) * X)),2 * n)` THEN
    ASM_REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `&a0 - q * &e:int = &0` THEN
    REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `q:int`; `--p:int`; `--p':int`] TSC_FORM_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `cl:(complex->bool)->bool`)) THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ] THEN
  MP_TAC(SPECL
   [`n:num`; `1`;
    `period_lattice (Cx(real_of_int q)) (Cx(real_of_int(--p)) + X)`;
    `period_lattice (Cx(&a0)) (Cx(&b0) + Cx(&e) * X)`]
   IMQ_ORDER_IDEAL_CLASS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `Cx(&e)` THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; GSYM PERIOD_LATTICE_SCALE] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[TSC_CX_INT];
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM TSC_CX_INT] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(q:int = &0)` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "E" MP_TAC THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* The proper automorphs of a form, for n > 1. If the matrix (p,q; r,s) of   *)
(* determinant 1 maps (a,b,c) to itself, then t = (p w1 + q w2) / w1 maps    *)
(* J(a,b) into itself, so t = u + v sqrt(-n) with integers u, v, and         *)
(* p = u - v b, q = v a, r = -v c, s = u + v b, u^2 + n v^2 = 1; so v = 0.   *)
(* ------------------------------------------------------------------------- *)

let TSC_FORM_AUTOMORPH = prove
 (`!n a b c k11 k12 k21 k22:int.
        squarefree n /\ (n == 1) (mod 4) /\ 1 < n /\
        &0 < a /\ a * c - b pow 2 = &n /\
        k11 * k22 - k12 * k21 = &1 /\
        a * k11 pow 2 + &2 * b * k11 * k12 + c * k12 pow 2 = a /\
        a * k11 * k21 + b * (k11 * k22 + k12 * k21) + c * k12 * k22 = b
        ==> k11 = &1 /\ k12 = &0 /\ k21 = &0 /\ k22 = &1 \/
            k11 = -- &1 /\ k12 = &0 /\ k21 = &0 /\ k22 = -- &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_FORM_IDEAL) THEN
  MP_TAC(SPEC_ALL TSC_FORM_BASIS) THEN
  MP_TAC(SPEC `n:num` IMQ_ORDER_MAXIMAL) THEN
  MP_TAC(SPEC `n:num` TSC_BASE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `X = ii * Cx(sqrt(&n))` THEN STRIP_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(real_of_int a) * Cx(real_of_int c) - Cx(real_of_int b) pow 2 =
    Cx(&n) /\
    Cx(real_of_int k11) * Cx(real_of_int k22) -
    Cx(real_of_int k12) * Cx(real_of_int k21) = Cx(&1) /\
    Cx(real_of_int a) * Cx(real_of_int k11) pow 2 +
    Cx(&2) * Cx(real_of_int b) * Cx(real_of_int k11) * Cx(real_of_int k12) +
    Cx(real_of_int c) * Cx(real_of_int k12) pow 2 = Cx(real_of_int a) /\
    Cx(real_of_int a) * Cx(real_of_int k11) * Cx(real_of_int k21) +
    Cx(real_of_int b) *
    (Cx(real_of_int k11) * Cx(real_of_int k22) +
     Cx(real_of_int k12) * Cx(real_of_int k21)) +
    Cx(real_of_int c) * Cx(real_of_int k12) * Cx(real_of_int k22) =
    Cx(real_of_int b)`
   (LABEL_TAC "cx") THENL
   [ASM_REWRITE_TAC[GSYM TSC_CX_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(real_of_int a) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = (Cx(real_of_int k11) * Cx(real_of_int a) +
          Cx(real_of_int k12) * (Cx(real_of_int b) + X)) /
         Cx(real_of_int a)` THEN
  SUBGOAL_THEN
   `c0 * Cx(real_of_int a) =
    Cx(real_of_int k11) * Cx(real_of_int a) +
    Cx(real_of_int k12) * (Cx(real_of_int b) + X) /\
    c0 * (Cx(real_of_int b) + X) =
    Cx(real_of_int k21) * Cx(real_of_int a) +
    Cx(real_of_int k22) * (Cx(real_of_int b) + X)`
   (LABEL_TAC "c0") THENL
   [EXPAND_TAC "c0" THEN
    USE_THEN "cx" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`X pow 2 = --Cx(&n)`; `~(Cx(real_of_int a) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `1`;
    `period_lattice (Cx(real_of_int a)) (Cx(real_of_int b) + X)`;
    `c0:complex`] IMQP_INVERTIBLE_MULTIPLIER) THEN
  ASM_REWRITE_TAC[IMQP_MULTIPLIER_BASIS; IN_PERIOD_LATTICE; LATTICE_POINT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`k11:int`; `k12:int`];
      MAP_EVERY EXISTS_TAC [`k21:int`; `k22:int`]] THEN
    REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; COMPLEX_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(v * a - k12:int = &0 /\ u * a - (k11 * a + k12 * b):int = &0) /\
    (u + v * b - k22:int = &0 /\
     u * b - v * &n - (k21 * a + k22 * b):int = &0)`
   (LABEL_TAC "V") THENL
   [REWRITE_TAC[int_eq; int_of_num_th] THEN CONJ_TAC THEN
    MATCH_MP_TAC IMQP_INDEPENDENT THEN EXISTS_TAC `X:complex` THEN
    ASM_REWRITE_TAC[TSC_CX_INT] THEN
    USE_THEN "c0" MP_TAC THEN UNDISCH_TAC `X pow 2 = --Cx(&n)` THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(u:int) pow 2 + &n * v pow 2 = &1` ASSUME_TAC THENL
   [USE_THEN "V" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`k11 * k22 - k12 * k21:int = &1`; `a * c - (b:int) pow 2 = &n`;
      `~(a:int = &0)`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `v:int = &0` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&n:int`; `&1:int`; `(v:int) pow 2`] INT_LE_LMUL) THEN
    ASM_SMT_TAC[INT_LE_POW_2; INT_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `k12:int = &0 /\ k21:int = &0 /\ k11:int = u /\ k22:int = u /\
    (u - &1) * (u + &1):int = &0`
  MP_TAC THENL
   [USE_THEN "V" MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(u:int) pow 2 + &n * &0 pow 2 = &1`; `~(a:int = &0)`] THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[INT_ENTIRE] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Squares of the class group. If u^2 + n v^2 = m w^2 with w not 0, then m   *)
(* is a quadratic residue modulo every prime p of n that does not divide m   *)
(* (after removing common factors p of u and w, which divide v as well       *)
(* because n is squarefree). With the principal genus theorem: the product   *)
(* of the classes of J(a,b) and J(a',b'), a and a' prime to 2 n, is a        *)
(* square exactly if a a' is a quadratic residue at every prime of n.        *)
(* ------------------------------------------------------------------------- *)

let TSC_NORM_RESIDUE = prove
 (`!n p m. squarefree n /\ prime p /\ p divides n /\ ~(&p divides m) /\
           (?u v w:int. ~(w = &0) /\
                        u pow 2 + &n * v pow 2 = m * w pow 2)
           ==> int_jacobi(m,&p) = &1`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `!w u v:int. ~(w = &0) /\ u pow 2 + &n * v pow 2 = m * w pow 2
                ==> int_jacobi(m,&p) = &1`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
  REWRITE_TAC[INT_ABS_POS] THEN X_GEN_TAC `w:int` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&p divides (&n:int) /\ ~(&p:int = &0) /\ &2:int <= &p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM num_divides; INT_OF_NUM_EQ; INT_OF_NUM_LE;
                 PRIME_IMP_NZ; PRIME_GE_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `&p divides (u:int) /\ &p divides (w:int)` THENL
   [ALL_TAC;
    MATCH_MP_TAC TNL_JACOBI_SQUARE_RATIO THEN
    MAP_EVERY EXISTS_TAC [`u:int`; `w:int`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(u:int) pow 2 + &n * v pow 2 = m * w pow 2`;
      `&p divides (&n:int)`] THEN
    CONV_TAC INTEGER_RULE] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (X_CHOOSE_TAC `u1:int`)
    (X_CHOOSE_TAC `w1:int`) o REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `&p divides (v:int)` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) pow 2 divides &n` MP_TAC THENL
     [SUBGOAL_THEN `coprime((v:int) pow 2,&p pow 2)` MP_TAC THENL
       [MATCH_MP_TAC(INTEGER_RULE
         `!a b:int. coprime(a,b) ==> coprime(a pow 2,b pow 2)`) THEN
        ASM_SIMP_TAC[TNL_COPRIME_PRIME];
        ALL_TAC] THEN
      UNDISCH_TAC `(u:int) pow 2 + &n * v pow 2 = m * w pow 2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[INT_OF_NUM_POW; num_divides; squarefree]];
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `v1:int`)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w1:int`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN
    SUBGOAL_THEN `&0:int < abs w1` MP_TAC THENL
     [ASM_SMT_TAC[INT_ABS_NZ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&2:int`; `&p:int`; `abs(w1:int)`] INT_LE_RMUL) THEN
    ASM_REWRITE_TAC[INT_ABS_POS] THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`u1:int`; `v1:int`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC `(u:int) pow 2 + &n * v pow 2 = m * w pow 2` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(&p:int = &0)` THEN
      CONV_TAC INT_RING]]);;

let TSC_SQUARE_CLASS = prove
 (`!n a b c a' b' c':int.
        squarefree n /\ (n == 1) (mod 4) /\
        &0 < a /\ a * c - b pow 2 = &n /\ coprime(a,&2 * &n) /\
        &0 < a' /\ a' * c' - b' pow 2 = &n /\ coprime(a',&2 * &n)
        ==> ((?d. d IN group_carrier
                        (class_group(ring_of_integers(imq_field n))) /\
                  group_mul (class_group(ring_of_integers(imq_field n)))
                    (ideal_class (ring_of_integers(imq_field n))
                      (period_lattice (Cx(real_of_int a))
                         (Cx(real_of_int b) + ii * Cx(sqrt(&n)))))
                    (ideal_class (ring_of_integers(imq_field n))
                      (period_lattice (Cx(real_of_int a'))
                         (Cx(real_of_int b') + ii * Cx(sqrt(&n))))) =
                  group_pow (class_group(ring_of_integers(imq_field n)))
                            d 2) <=>
             (!p. prime p /\ p divides n
                  ==> int_jacobi(a * a',&p) = &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TSC_FORM_IDEAL) THEN
  MP_TAC(SPECL [`n:num`; `a':int`; `b':int`; `c':int`] TSC_FORM_IDEAL) THEN
  MP_TAC(SPEC `n:num` IMQ_FIELD) THEN
  MP_TAC(SPEC `n:num` TSC_IMQ_CLAUSES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `J = period_lattice (Cx(real_of_int a))
                       (Cx(real_of_int b) + ii * Cx(sqrt(&n)))` THEN
  ABBREV_TAC
   `J' = period_lattice (Cx(real_of_int a'))
                        (Cx(real_of_int b') + ii * Cx(sqrt(&n)))` THEN
  REPLICATE_TAC 4 STRIP_TAC THEN
  ABBREV_TAC `j = ideal_prod (ring_of_integers(imq_field n)) J J'` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(imq_field n)) j /\ ~(j = {Cx(&0)}) /\
    group_mul (class_group(ring_of_integers(imq_field n)))
      (ideal_class (ring_of_integers(imq_field n)) J)
      (ideal_class (ring_of_integers(imq_field n)) J') =
    ideal_class (ring_of_integers(imq_field n)) j /\
    &(ideal_norm (ring_of_integers(imq_field n)) j):int = a * a'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IDEAL_PROD; CLASS_GROUP_MUL; IDEAL_PROD_EQ_ZERO;
     IDEAL_NORM_MUL; RING_OF_INTEGERS_FINITE_QUOTIENT; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IMAGINARY_QUADRATIC_SQUARE_CLASS] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC TSC_NORM_RESIDUE THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[GSYM TNL_COPRIME_PRIME] THEN
    MAP_EVERY UNDISCH_TAC
     [`coprime(a:int,&2 * &n)`; `coprime(a':int,&2 * &n)`] THEN
    SUBGOAL_THEN `&p divides (&n:int)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`imq_field n`; `ii * Cx(sqrt(&n))`; `n:num`;
                   `j:complex->bool`] PGT_RESIDUES_IMP_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[num_coprime; GSYM INT_OF_NUM_MUL] THEN
      MAP_EVERY UNDISCH_TAC
       [`coprime(a:int,&2 * &n)`; `coprime(a':int,&2 * &n)`] THEN
      CONV_TAC INTEGER_RULE;
      X_GEN_TAC `q:num` THEN ASM_SMT_TAC[INT_JACOBI_NUMS; PRIME_IMP_NZ]]]);;
