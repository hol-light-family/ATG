(* ========================================================================= *)
(* Quadratic fields: classes of ideals of equal norm, and the squares of the *)
(* class group of an imaginary quadratic field. Let k be a number field of   *)
(* degree 2 over its prime field Q = subfield_generated k {}, O its ring of  *)
(* integers, [j] the class of a nonzero ideal j of O, N the ideal norm and s *)
(* the conjugation of k.                                                     *)
(*                                                                           *)
(* Ideals of equal norm: if N(a) = N(b) then [a][b] = [a + b]^2              *)
(* (QUADRATIC_FIELD_CLASS_EQUAL_NORM), for real and imaginary fields alike.  *)
(*                                                                           *)
(* The norm of an integer: for x^2 = d with d squarefree, d <> 1, and z in   *)
(* O, 2 z = a + b x with integers a, b, a^2 - d b^2 = 4 n, where n is the    *)
(* norm of z and |n| is the norm of the ideal z O; a == b (mod 2) if d == 1  *)
(* (mod 4), and a, b are even otherwise (QUADRATIC_FIELD_INTEGER_NORM). For  *)
(* integers u, v, not both 0, the ideal (u + v x) O has norm |u^2 - d v^2|   *)
(* (QGN_PRINCIPAL_NORM).                                                     *)
(*                                                                           *)
(* The squares of the class group: for x^2 = -d with d squarefree, the class *)
(* of a nonzero ideal j is a square iff N(j) is a norm from k, that is, iff  *)
(* u^2 + d v^2 = N(j) w^2 for integers u, v, w with w <> 0                   *)
(* (IMAGINARY_QUADRATIC_SQUARE_CLASS; the principal genus theorem in norm    *)
(* form). This is the step "by calculating norms" of the summary of Redei's  *)
(* method in A. Smith, "The congruent numbers have positive natural density" *)
(* (arXiv 1603.08479), section 2.                                            *)
(*                                                                           *)
(* Routes. Equal norms: j s(j) = N(j) O (QUADRATIC_FIELD_IDEAL_MUL_CONJUGATE *)
(* of ANT/quadratic_ideals.ml), so [s(j)] = [j]^-1 (QGN_CONJ_CLASS), and for *)
(* N(a) = N(b)                                                               *)
(*   a (s(a) + s(b)) = a s(a) + a s(b) = s(b) b + s(b) a = s(b) (a + b)      *)
(* (QGN_EQUAL_NORM_IDEALS), whence [a][a + b]^-1 = [b]^-1[a + b]. The norm   *)
(* of an integer: the coordinates of QUADRATIC_FIELD_INTEGRAL_COORDINATES of *)
(* ANT/quadratic.ml, N(2 z) = 4 N(z) and N(a + b x) = a^2 - d b^2. Squares:  *)
(* if [j] = [b]^2 then a1 j = a2 b^2 for nonzero a1, a2 in O, so N(a1 O)     *)
(* N(j) = N(a2 O) N(b)^2 (QGN_CLASS_EQ_NORMS) with 4 N(ai O) = Ai^2 + d Bi^2 *)
(* (QGN_PRINCIPAL_NORM_FORM), and                                            *)
(*   N(j) (A1^2 + d B1^2)^2 =                                                *)
(*   ((A1 A2 + d B1 B2)^2 + d (A1 B2 - A2 B1)^2) N(b)^2                      *)
(* (QGN_NORM_FORM_ARITH); conversely if u^2 + d v^2 = N(j) w^2 with w <> 0   *)
(* then the ideals w j and (u + v x) O have equal norms, and [j] = [w j][(u  *)
(* + v x) O] is the square of the class of their sum.                        *)
(*                                                                           *)
(* Uses: Library/pocklington.ml (squarefree), Library/grouptheory.ml,        *)
(* Library/ringtheory.ml, Library/fieldtheory.ml, Library/ring_det.ml        *)
(* (algebra_norm, ALGEBRA_NORM_MUL), Library/galois.ml (galois_group),       *)
(* ANT/algmisc.ml (INT_DIVIDES_NUM_OF_INT_ABS), ANT/ideal_arith.ml (ideal    *)
(* products), ANT/dedekind.ml, ANT/dedekind_struct.ml (ideal_class),         *)
(* ANT/ideal_norm.ml (IDEAL_NORM_MUL), ANT/numfield.ml,                      *)
(* ANT/ring_of_integers.ml, ANT/norm_index.ml                                *)
(* (NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_Q), ANT/classgroup.ml,                 *)
(* ANT/classgroup_group.ml (the class group), ANT/quadratic.ml,              *)
(* ANT/nf_decomposition.ml (the Galois group on the ideals of O) and         *)
(* ANT/quadratic_ideals.ml.                                                  *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/galois.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/quadratic_ideals.ml";;

(* ------------------------------------------------------------------------- *)
(* Three general lemmas: x z^-1 = y^-1 z gives x y = z^2 in an abelian       *)
(* group; a sum of two ideals is zero iff both are; the image of a sum of    *)
(* two sets under a ring homomorphism.                                       *)
(* ------------------------------------------------------------------------- *)

let QGN_ABELIAN_GROUP_SQUARE = prove
 (`!(G:A group) (x:A) (y:A) (z:A).
        abelian_group G /\
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\
        group_mul G x (group_inv G z) = group_mul G (group_inv G y) z
        ==> group_mul G x y = group_pow G z 2`,
  ASM_SMT_TAC[GROUP_POW_2; ABELIAN_GROUP_DIV_EQ_DIV; group_div; abelian_group;
    GROUP_INV]);;

let QGN_RING_SETADD_EQ_ZERO = prove
 (`!(r:A ring) (a:A->bool) (b:A->bool).
        ring_ideal r a /\ ring_ideal r b
        ==> (ring_setadd r a b = {ring_0 r} <=>
             a = {ring_0 r} /\ b = {ring_0 r})`,
  ASM_SMT_TAC[RING_SETADD_SUPERSET_LEFT; RING_SETADD_SUPERSET_RIGHT;
    IN_RING_IDEAL_0; RING_IDEAL_IMP_SUBSET; RING_SETADD_SING; RING_ADD_LZERO;
    RING_0]);;

let QGN_IMAGE_RING_SETADD = prove
 (`!(f:A->B) (r:A ring) (r':B ring) (s:A->bool) (t:A->bool).
        ring_homomorphism(r,r') f /\
        s SUBSET ring_carrier r /\ t SUBSET ring_carrier r
        ==> IMAGE f (ring_setadd r s t) =
            ring_setadd r' (IMAGE f s) (IMAGE f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_setadd] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x y. x IN s /\ y IN t ==> (f:A->B)(g x y) = h (f x) (f y))
    ==> IMAGE f {g x y | x IN s /\ y IN t} =
        {h x y | x IN IMAGE f s /\ y IN IMAGE f t}`) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism g on a finite sum: if g(y u) = a u + b u for the indices   *)
(* u, then g maps the sum of the y u to the sum of the a u plus the sum of   *)
(* the b u.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HYF_SUM_HOMOMORPHISM_MUL = prove
 (`!(G:A group) (H:B group) (g:A->B) (h:K->bool) (y:K->A) (a:K->B) (b:K->B).
        abelian_group H /\ group_homomorphism(G,H) g /\ FINITE h /\
        (!u. u IN h
             ==> y u IN group_carrier G /\ a u IN group_carrier H /\
                 b u IN group_carrier H /\
                 g(y u) = group_mul H (a u) (b u))
        ==> g(group_sum G h y) =
            group_mul H (group_sum H h a) (group_sum H h b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `g:A->B`; `h:K->bool`; `y:K->A`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_SUM_MUL; FINITE_RESTRICT] THEN
  ASM_SMT_TAC[GROUP_SUM_EQ; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* A square root of an integer is an integer of k; an element of a Galois    *)
(* group maps a sum of ideals of the integers to the sum of the images; in a *)
(* quadratic field the class of the conjugate ideal is the inverse class.    *)
(* ------------------------------------------------------------------------- *)

let QGN_SQRT_INTEGER = prove
 (`!(k:A ring) (x:A) (d:int).
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d
        ==> x IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  ASM_SMT_TAC[INTEGRAL_ELEMENT_QUADRATIC; RING_OF_INT_0; RING_MUL_LZERO;
    RING_ADD_LZERO; RING_OF_INT; RING_OF_INT_NEG; RING_ADD_RNEG]);;

(* Euler's criterion for square roots modulo an ideal: if s^2 = t^2 = a in   *)
(* an integral domain and t = s^q modulo a proper ideal that contains the    *)
(* odd prime q, q not dividing a, then t = e s, where e = 1 or -1 is the     *)
(* residue of a^((q-1)/2) modulo q.                                          *)

let QGN_SQRT_CONGRUENCE = prove
 (`!(r:A ring) Q q a e s t.
        integral_domain r /\ proper_ideal r Q /\
        prime q /\ ~(q = 2) /\ ~(&q divides a) /\ ring_of_num r q IN Q /\
        s IN ring_carrier r /\ t IN ring_carrier r /\
        ring_pow r s 2 = ring_of_int r a /\
        ring_pow r t 2 = ring_of_int r a /\
        ring_sub r t (ring_pow r s q) IN Q /\
        (e = &1 \/ e = -- &1) /\
        (a pow ((q - 1) DIV 2) == e) (mod &q)
        ==> t = ring_mul r (ring_of_int r e) s`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP (INT_RING
   `e = &1 \/ e = -- &1 ==> e * e:int = &1`)) MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [proper_ideal]) THEN
  SUBGOAL_THEN `?k. q = 2 * k + 1` (X_CHOOSE_TAC `k:num`) THENL
   [MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS; ADD1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q - 1) DIV 2 = k` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:int` o MATCH_MP (INTEGER_RULE
   `(x:int == e) (mod n) ==> ?m. x = e + n * m`)) THEN
  SUBGOAL_THEN
   `ring_pow r (s:A) q = ring_mul r (ring_of_int r (a pow k)) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_1; RING_OF_INT_POW];
    UNDISCH_THEN `q = 2 * k + 1` (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `ring_sub r t (ring_mul r (ring_of_int r e) s):A IN Q`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r t (ring_mul r (ring_of_int r e) s):A =
      ring_add r (ring_sub r t (ring_pow r s q))
                 (ring_mul r (ring_of_num r q)
                             (ring_mul r (ring_of_int r m) s))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL;
                      RING_OF_INT_OF_NUM] THEN
      RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_ADD; IN_RING_IDEAL_RMUL; RING_MUL;
                   RING_OF_INT]];
    ALL_TAC] THEN
  ASM_CASES_TAC `t:A = ring_mul r (ring_of_int r e) s` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`; `q:num`; `&4 * a:int`]
    RING_OF_INT_PROPER_IDEAL_PRIME_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; NOT_IMP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `t:A`; `s:A`; `ring_of_int r e:A`]
     (INTEGRAL_DOMAIN_RULE
       `!r t s c:A.
          integral_domain r /\ ring_pow r t 2 = ring_pow r s 2 /\
          ring_mul r c c = ring_1 r /\ ~(t = ring_mul r c s)
          ==> ring_mul r (ring_sub r t (ring_mul r c s))
                         (ring_sub r t (ring_mul r c s)) =
              ring_mul r (ring_of_num r 4) (ring_pow r s 2)`)) THEN
    ASM_SMT_TAC[RING_OF_INT; RING_OF_INT_MUL; RING_OF_INT_1;
      RING_OF_INT_OF_NUM; IN_RING_IDEAL_RMUL; RING_SUB; RING_MUL];
    SUBST1_TAC(INT_ARITH `&4:int = &2 * &2`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `(q:int) divides (b * b) * a ==> coprime(q,b) ==> q divides a`)) THEN
    ASM_SIMP_TAC[GSYM num_coprime; PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME;
                 PRIME_2]]);;

let QGN_CONJ_SETADD = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (f:B->B) (a:B->bool) (b:B->bool).
        f IN group_carrier(galois_group (k,l) h) /\
        a SUBSET ring_carrier(ring_of_integers l) /\
        b SUBSET ring_carrier(ring_of_integers l)
        ==> IMAGE f (ring_setadd (ring_of_integers l) a b) =
            ring_setadd (ring_of_integers l) (IMAGE f a) (IMAGE f b)`,
  ASM_SMT_TAC[QGN_IMAGE_RING_SETADD;
    GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let QGN_CONJ_CLASS = prove
 (`!(k:A ring) (s:A->A) (j:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        s IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        ~(s = I) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
        ==> ideal_class (ring_of_integers k) (IMAGE s j) =
            group_inv (class_group(ring_of_integers k))
                      (ideal_class (ring_of_integers k) j)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GALOIS_GROUP_RING_OF_INTEGERS_IDEAL; CLASS_GROUP_INV;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
    QUADRATIC_FIELD_IDEAL_MUL_CONJUGATE;
    PRINCIPAL_IDEAL_IDEAL_GENERATED_SING]);;

(* ------------------------------------------------------------------------- *)
(* Ideals of equal norm: a s(a + b) = s(b) (a + b), and [a][b] = [a + b]^2.  *)
(* ------------------------------------------------------------------------- *)

let QGN_EQUAL_NORM_IDEALS = prove
 (`!(k:A ring) (s:A->A) (a:A->bool) (b:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        s IN group_carrier(galois_group (subfield_generated k {},k) I) /\
        ~(s = I) /\
        ring_ideal (ring_of_integers k) a /\ ~(a = {ring_0 k}) /\
        ring_ideal (ring_of_integers k) b /\ ~(b = {ring_0 k}) /\
        ideal_norm (ring_of_integers k) a = ideal_norm (ring_of_integers k) b
        ==> ideal_prod (ring_of_integers k) a
              (IMAGE s (ring_setadd (ring_of_integers k) a b)) =
            ideal_prod (ring_of_integers k) (IMAGE s b)
              (ring_setadd (ring_of_integers k) a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->A`] GALOIS_GROUP_RING_OF_INTEGERS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `a:A->bool` th) THEN MP_TAC(SPEC `b:A->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->A`]
    QUADRATIC_FIELD_IDEAL_MUL_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `a:A->bool` th) THEN MP_TAC(SPEC `b:A->bool` th)) THEN
  ASM_SMT_TAC[QGN_CONJ_SETADD; RING_IDEAL_IMP_SUBSET;
    IDEAL_PROD_SETADD_LDISTRIB; IDEAL_PROD_COMM; RING_SETADD_SYM]);;

let QUADRATIC_FIELD_CLASS_EQUAL_NORM = prove
 (`!(k:A ring) (a:A->bool) (b:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        ring_ideal (ring_of_integers k) a /\ ~(a = {ring_0 k}) /\
        ring_ideal (ring_of_integers k) b /\ ~(b = {ring_0 k}) /\
        ideal_norm (ring_of_integers k) a = ideal_norm (ring_of_integers k) b
        ==> group_mul (class_group(ring_of_integers k))
                      (ideal_class (ring_of_integers k) a)
                      (ideal_class (ring_of_integers k) b) =
            group_pow (class_group(ring_of_integers k))
                      (ideal_class (ring_of_integers k)
                         (ring_setadd (ring_of_integers k) a b)) 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL QUADRATIC_FIELD_CONJUGATION_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(SPEC_ALL QGN_EQUAL_NORM_IDEALS) THEN
  ASM_SMT_TAC[QGN_RING_SETADD_EQ_ZERO; RING_IDEAL_SETADD; RING_OF_INTEGERS;
    QGN_ABELIAN_GROUP_SQUARE; ABELIAN_CLASS_GROUP; IDEAL_CLASS_IN_CLASS_GROUP;
    QGN_CONJ_CLASS; GALOIS_GROUP_RING_OF_INTEGERS_IDEAL; CLASS_GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The norm of an integer of k = Q(x), x^2 = d squarefree, d <> 1, and the   *)
(* norms of principal ideals.                                                *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FIELD_INTEGER_NORM = prove
 (`!(k:A ring) (x:A) (d:int) (z:A).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
        squarefree(num_of_int(abs d)) /\ ~(d = &1) /\
        z IN ring_carrier(ring_of_integers k)
        ==> ?a b n:int.
              ring_mul k (ring_of_num k 2) z =
              ring_add k (ring_of_int k a) (ring_mul k (ring_of_int k b) x) /\
              a pow 2 - d * b pow 2 = &4 * n /\
              (if (d == &1) (mod &4) then (&2:int) divides a - b
               else (&2:int) divides a /\ (&2:int) divides b) /\
              algebra_norm (subfield_generated k {},k) I z = ring_of_int k n /\
              (~(z = ring_0 k)
               ==> (&(ideal_norm (ring_of_integers k)
                        (ideal_generated (ring_of_integers k) {z})):int) =
                   abs n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP NUMBER_FIELD_IMP_FIELD th) THEN
                        STRIP_ASSUME_TAC(REWRITE_RULE[number_field] th)) THEN
  MP_TAC(SPEC_ALL SQRT_SQUAREFREE_NOT_IN_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((&4:int) divides d)` ASSUME_TAC THENL
   [ASM_SMT_TAC[squarefree; INT_DIVIDES_NUM_OF_INT_ABS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL QUADRATIC_FIELD_INTEGRAL_COORDINATES) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `n:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `n:int`] THEN
  ASM_SIMP_TAC[INT_SQUARE_SUB_MUL_SQUARE_MOD_4] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT; RING_OF_NUM;
                 NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER;
       RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `algebra_norm (subfield_generated k {},k) I (ring_of_num k 2:A) =
      ring_of_num k 4 /\
      algebra_norm (subfield_generated k {},k) I
        (ring_mul k (ring_of_num k 2) z:A) =
      ring_mul k (ring_of_num k 4) (ring_of_int k n)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x:A`; `d:int`]
        QUADRATIC_FIELD_NORM_TRACE_SQRT) THEN
      ASM_SMT_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_OF_INT;
        RING_OF_INT_MUL; RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    ASM_SMT_TAC[ALGEBRA_NORM_MUL; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
      RING_OF_NUM; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SMT_TAC[NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_Q; RING_OF_INT_EQ_CHAR_0]);;

let QGN_PRINCIPAL_NORM = prove
 (`!(k:A ring) (x:A) (d:int) (u:int) (v:int).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
        squarefree(num_of_int(abs d)) /\ ~(d = &1) /\
        ~(u = &0 /\ v = &0)
        ==> ring_add k (ring_of_int k u) (ring_mul k (ring_of_int k v) x) IN
            ring_carrier(ring_of_integers k) /\
            ~(ring_add k (ring_of_int k u) (ring_mul k (ring_of_int k v) x) =
              ring_0 k) /\
            (&(ideal_norm (ring_of_integers k)
                 (ideal_generated (ring_of_integers k)
                    {ring_add k (ring_of_int k u)
                                (ring_mul k (ring_of_int k v) x)})):int) =
            abs(u pow 2 - d * v pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP NUMBER_FIELD_IMP_FIELD th) THEN
                        STRIP_ASSUME_TAC(REWRITE_RULE[number_field] th)) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_MUL; RING_OF_INT; RING_OF_INTEGERS;
     QUADRATIC_FIELD_INT_COORDINATES_EQ; RING_OF_INT_0; RING_MUL_LZERO;
     RING_ADD_LZERO; QGN_SQRT_INTEGER; SQRT_SQUAREFREE_NOT_IN_PRIME_SUBFIELD];
    ALL_TAC] THEN
  ABBREV_TAC
   `y:A = ring_add k (ring_of_int k u) (ring_mul k (ring_of_int k v) x)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`] NUMBER_FIELD_IDEAL_NORM_PRINCIPAL_Q) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `d:int`; `u:int`; `v:int`]
    QUADRATIC_FIELD_NORM_TRACE_SQRT) THEN
  ASM_SIMP_TAC[SQRT_SQUAREFREE_NOT_IN_PRIME_SUBFIELD; RING_OF_INT_EQ_CHAR_0]);;

let QGN_NEG_SQUAREFREE = prove
 (`!d:num. squarefree d
           ==> squarefree(num_of_int(abs(-- &d:int))) /\
               ~(-- &d:int = &1)`,
  ASM_SMT_TAC[]);;

let QGN_PRINCIPAL_NORM_FORM = prove
 (`!(k:A ring) (x:A) (d:num) (z:A).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &d) /\
        squarefree d /\
        z IN ring_carrier(ring_of_integers k) /\ ~(z = ring_0 k)
        ==> ?a b:int.
              a pow 2 + &d * b pow 2 =
              &4 * &(ideal_norm (ring_of_integers k)
                       (ideal_generated (ring_of_integers k) {z}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QGN_NEG_SQUAREFREE) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `-- &d:int`; `z:A`]
    QUADRATIC_FIELD_INTEGER_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[INT_LE_MUL; INT_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The squares of the class group of an imaginary quadratic field.           *)
(* ------------------------------------------------------------------------- *)

let QGN_NORM_IMP_SQUARE_CLASS = prove
 (`!(k:A ring) (x:A) (d:num) (j:A->bool) (u:int) (v:int) (w:int).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &d) /\
        squarefree d /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        ~(w = &0) /\
        u pow 2 + &d * v pow 2 =
        &(ideal_norm (ring_of_integers k) j) * w pow 2
        ==> ?c. c IN group_carrier(class_group(ring_of_integers k)) /\
                ideal_class (ring_of_integers k) j =
                group_pow (class_group(ring_of_integers k)) c 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QGN_NEG_SQUAREFREE) THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IDEAL_NORM_POS) THEN
  SUBGOAL_THEN `~(u:int = &0 /\ v:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `-- &d:int`; `u:int`; `v:int`]
    QGN_PRINCIPAL_NORM) THEN
  ASM_REWRITE_TAC[INT_ARITH `u - -- d * v:int = u + d * v`; INT_ABS_MUL;
                  INT_ABS_NUM; INT_ABS_POW; INT_POW2_ABS] THEN
  ABBREV_TAC
   `y:A = ring_add k (ring_of_int k u) (ring_mul k (ring_of_int k v) x)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:int`] RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `p:A->bool = ideal_generated (ring_of_integers k) {ring_of_int k w}` THEN
  ABBREV_TAC `b:A->bool = ideal_generated (ring_of_integers k) {y}` THEN
  DISCH_TAC THEN
  ABBREV_TAC `a:A->bool = ideal_prod (ring_of_integers k) p j` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (a:A->bool) /\ ~(a = {ring_0 k}) /\
    ideal_norm (ring_of_integers k) a = ideal_norm (ring_of_integers k) b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_NORM_MUL; IDEAL_PROD_EQ_ZERO; RING_IDEAL_IDEAL_PROD;
     RING_OF_INTEGERS; INT_OF_NUM_MUL; INT_OF_NUM_POW;
     INT_POW2_ABS; RING_IDEAL_IDEAL_GENERATED;
       RING_OF_INTEGERS_FINITE_QUOTIENT;
         IDEAL_GENERATED_EQ_0; RING_OF_INT_IN_RING_OF_INTEGERS; number_field;
         RING_OF_INT_EQ_0_CHAR_0];
    ALL_TAC] THEN
  EXISTS_TAC
   `ideal_class (ring_of_integers k)
      (ring_setadd (ring_of_integers k) (a:A->bool) b)` THEN
  ASM_SMT_TAC[QGN_RING_SETADD_EQ_ZERO; IDEAL_CLASS_IN_CLASS_GROUP;
    RING_OF_INTEGERS; RING_IDEAL_SETADD; QUADRATIC_FIELD_CLASS_EQUAL_NORM;
    CLASS_GROUP_MUL; IDEAL_CLASS_EQ_ID; GROUP_MUL_LID; GROUP_MUL_RID;
      RING_IDEAL_IDEAL_GENERATED; PRINCIPAL_IDEAL_IDEAL_GENERATED_SING;
        IDEAL_GENERATED_EQ_0; RING_OF_INT_IN_RING_OF_INTEGERS; number_field;
        RING_OF_INT_EQ_0_CHAR_0]);;

let QGN_CLASS_EQ_NORMS = prove
 (`!(k:A ring) (i:A->bool) (j:A->bool).
        number_field k /\
        ring_ideal (ring_of_integers k) i /\ ~(i = {ring_0 k}) /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        ideal_class (ring_of_integers k) i = ideal_class (ring_of_integers k) j
        ==> ?(a:A) (b:A).
                  a IN ring_carrier(ring_of_integers k) /\
                  b IN ring_carrier(ring_of_integers k) /\
                  ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
                  ideal_norm (ring_of_integers k)
                    (ideal_generated (ring_of_integers k) {a}) *
                  ideal_norm (ring_of_integers k) i =
                  ideal_norm (ring_of_integers k)
                    (ideal_generated (ring_of_integers k) {b}) *
                  ideal_norm (ring_of_integers k) j`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[IDEAL_CLASS_EQ; RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[IN_IDEAL_CLASS; RING_OF_INTEGERS; IDEAL_NORM_MUL;
    RING_IDEAL_IDEAL_GENERATED;
    RING_OF_INTEGERS_FINITE_QUOTIENT; IDEAL_GENERATED_EQ_0]);;

let QGN_NORM_FORM_ARITH = prove
 (`!(d:num) (n1:num) (n2:num) (m:num) (t:num)
    (a1:int) (b1:int) (a2:int) (b2:int).
        ~(n1 = 0) /\ n1 * m = n2 * t EXP 2 /\
        a1 pow 2 + &d * b1 pow 2 = &4 * &n1 /\
        a2 pow 2 + &d * b2 pow 2 = &4 * &n2
        ==> ?u v w:int.
                ~(w = &0) /\ u pow 2 + &d * v pow 2 = &m * w pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (MP_TAC o AP_TERM `int_of_num`) STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(a1 * a2 + &d * b1 * b2) * &t:int`;
    `(a1 * b2 - a2 * b1) * &t:int`;
    `&4 * &n1:int`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let QGN_SQUARE_CLASS_IMP_NORM = prove
 (`!(k:A ring) (x:A) (d:num) (j:A->bool) (c:(A->bool)->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &d) /\
        squarefree d /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
        c IN group_carrier(class_group(ring_of_integers k)) /\
        ideal_class (ring_of_integers k) j =
        group_pow (class_group(ring_of_integers k)) c 2
        ==> ?u v w:int.
                ~(w = &0) /\
                u pow 2 + &d * v pow 2 =
                &(ideal_norm (ring_of_integers k) j) * w pow 2`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[CLASS_GROUP; ideal_classes; IN_ELIM_THM; RING_OF_INTEGERS;
               LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:A->bool` THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[CLASS_GROUP_POW] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `j:A->bool`;
                 `ideal_pow (ring_of_integers k) (b:A->bool) 2`]
    QGN_CLASS_EQ_NORMS) THEN
  ASM_SMT_TAC[IDEAL_POW_EQ_ZERO; RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS;
    IDEAL_NORM_IDEAL_POW; RING_OF_INTEGERS_FINITE_QUOTIENT;
    QGN_PRINCIPAL_NORM_FORM; QGN_NORM_FORM_ARITH;
    IDEAL_NORM_POS; RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0]);;

let IMAGINARY_QUADRATIC_SQUARE_CLASS = prove
 (`!(k:A ring) (x:A) (d:num) (j:A->bool).
        number_field k /\
        extension_degree (subfield_generated k {},k) I = 2 /\
        x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k (-- &d) /\
        squarefree d /\
        ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k})
        ==> ((?c. c IN group_carrier(class_group(ring_of_integers k)) /\
                  ideal_class (ring_of_integers k) j =
                  group_pow (class_group(ring_of_integers k)) c 2) <=>
             (?u v w:int.
                  ~(w = &0) /\
                  u pow 2 + &d * v pow 2 =
                  &(ideal_norm (ring_of_integers k) j) * w pow 2))`,
  ASM_SMT_TAC[QGN_SQUARE_CLASS_IMP_NORM; QGN_NORM_IMP_SQUARE_CLASS]);;
