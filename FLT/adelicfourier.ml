(* ========================================================================= *)
(* Adelic additive characters.                                               *)
(*                                                                           *)
(* adelic_additive_character k psi: psi is a continuous function from the    *)
(* adele ring of the number field k to the complex numbers that turns        *)
(* addition into multiplication, sends 0 to 1 and is trivial on the          *)
(* principal adeles (without its conjunct psi <> 1; nontriviality is an      *)
(* explicit hypothesis where it is used).                                    *)
(*                                                                           *)
(* ADELIC_ADDITIVE_CHARACTER_NORM (here without psi <> 1): psi has values of *)
(* norm 1 on the adele ring. On the way ADELIC_ADDITIVE_CHARACTER_BOUNDED:   *)
(* psi is bounded, by the compact cover ADELE_RING_COMPACT_COVER of          *)
(* FLT/adele_ring.ml and continuity.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 73 theorems of this file are kept.  *)

needs "FLT/adele_ring.ml";;
needs "FLT/adelictrace.ml";;

(* ------------------------------------------------------------------------- *)
(* Adelic additive characters.                                               *)
(* ------------------------------------------------------------------------- *)

let adelic_additive_character = new_definition
 `adelic_additive_character (k:A ring) psi <=>
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN ring_carrier(adele_ring k)
               ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
        psi(ring_0(adele_ring k)) = Cx(&1) /\
        (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
        continuous_map (adele_topology k,euclidean) psi`;;

let ADELIC_ADDITIVE_CHARACTER_BOUNDED_LEMMA_1 = prove
 (`!(R:B ring) (tp:B topology) (D:A->bool) (h:A->B) (f:B->complex).
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> f(ring_add R x y) = f x * f y) /\
        (!a. a IN D ==> h a IN ring_carrier R /\ f(h a) = Cx(&1)) /\
        continuous_map (tp,euclidean) f /\
        (?c. compact_in tp c /\
             !x. x IN ring_carrier R
                 ==> ?a. a IN D /\ ring_sub R x (h a) IN c)
        ==> ?M. !x. x IN ring_carrier R ==> norm(f x) <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:B topology`; `euclidean:complex topology`;
                 `f:B->complex`; `c:B->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:A. a IN D /\ ring_sub R x ((h:A->B) a) IN c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(h:A->B) a`; `ring_sub R x ((h:A->B) a)`]) THEN
  ASM_SIMP_TAC[RING_SUB; COMPLEX_MUL_LID;
               RING_RULE `ring_add (r:B ring) y (ring_sub r x y) = x`] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An adelic additive character is bounded and has values of norm 1.         *)
(* ------------------------------------------------------------------------- *)

let ADELIC_ADDITIVE_CHARACTER_BOUNDED = prove
 (`!(k:A ring) psi.
        number_field k /\ adelic_additive_character k psi
        ==> ?M:real. !x. x IN ring_carrier(adele_ring k) ==> norm(psi x) <= M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_additive_character] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_BOUNDED_LEMMA_1 THEN
  MAP_EVERY EXISTS_TAC
   [`adele_topology(k:A ring)`; `ring_carrier(k:A ring)`;
    `adele_map(k:A ring)`] THEN
  ASM_SIMP_TAC[ADELE_RING_COMPACT_COVER]);;

let ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_POW = prove
 (`!(R:B ring) (f:B->complex) x.
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> f(ring_add R x y) = f x * f y) /\
        f(ring_0 R) = Cx(&1) /\ x IN ring_carrier R
        ==> !n. f(ring_mul R (ring_of_num R n) x) = f x pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; RING_MUL_LZERO; complex_pow; RING_ADD_RDISTRIB;
               RING_OF_NUM; RING_1; RING_MUL_LID; RING_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

let ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_LE1 = prove
 (`!(R:B ring) (f:B->complex) M.
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> f(ring_add R x y) = f x * f y) /\
        f(ring_0 R) = Cx(&1) /\
        (!x. x IN ring_carrier R ==> norm(f x) <= M)
        ==> !x. x IN ring_carrier R ==> norm(f x) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`norm((f:B->complex) x)`; `M:real`] REAL_ARCH_POW) THEN
  ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_POW;
    RING_MUL; RING_OF_NUM; COMPLEX_NORM_POW]);;

let ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_REAL = prove
 (`!(a:real) (b:real).
        &0 <= a /\ a <= &1 /\ b <= &1 /\ a * b = &1 ==> a = &1`,
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_NORM = prove
 (`!(R:B ring) (f:B->complex) M x.
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R
               ==> f(ring_add R x y) = f x * f y) /\
        f(ring_0 R) = Cx(&1) /\
        (!x. x IN ring_carrier R ==> norm(f x) <= M) /\
        x IN ring_carrier R
        ==> norm(f x) = &1`,
  ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_LE1;
    ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_REAL; NORM_POS_LE; RING_NEG; COMPLEX_NORM_MUL;
    RING_ADD_RNEG; COMPLEX_NORM_CX]);;

let ADELIC_ADDITIVE_CHARACTER_NORM = prove
 (`!(k:A ring) psi x.
        number_field k /\ adelic_additive_character k psi /\
        x IN ring_carrier(adele_ring k)
        ==> norm(psi x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_BOUNDED) THEN
  ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_NORM_LEMMA_NORM; adelic_additive_character]);;

(* ------------------------------------------------------------------------- *)
(* The standard adelic character.                                            *)
(* ------------------------------------------------------------------------- *)

let padic_standard_character = new_definition
 `padic_standard_character (q:A ring) p x =
    let l = @l. prime l /\ ring_of_num q l IN p in
    let r0 = adic_completion_ring (ring_of_integers q) p in
    let s = ring_fractionate r0 {b | ring_regular r0 b} in
    @c. ?a n. c = cexp(--(Cx(&2 * pi) * ii) *
                        Cx(real_of_int a / &l pow n)) /\
              ring_sub (fraction_ring r0) x
               (finite_adele_map (ring_of_integers q,q) I
                 (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
                 p) IN IMAGE s (ring_carrier r0)`;;

let rational_adelic_character = new_definition
 `rational_adelic_character (q:A ring) (z,a) =
    cproduct (complex_embeddings q)
             (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g)))) *
    cproduct {p | prime_ideal (ring_of_integers q) p /\
                  ~(p = {ring_0(ring_of_integers q)})}
             (\p. padic_standard_character q p (a p))`;;

let standard_adelic_character = new_definition
 `standard_adelic_character (k:A ring) x =
    rational_adelic_character (subfield_generated k {})
     (adelic_trace (subfield_generated k {},k) I x)`;;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_ARCH = prove
 (`!(q:A ring) (g:A->complex) m d.
  number_field q /\ ring_homomorphism(q,complex_ring) g /\ ~(d = 0)
  ==> g(ring_div q (ring_of_int q m) (ring_of_num q d)) =
      Cx(real_of_int m / &d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [ring_div; RING_OF_INT; RING_INV; RING_OF_NUM;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_INV th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
      NUMBER_FIELD_RING_OF_NUM_EQ_0]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_INT;
              COMPLEX_RING_OF_NUM; CX_DIV; complex_div]);;

let PRIME_NUMBER_FIELD_COMPLEX_EMBEDDINGS_SING = prove
 (`!(q:A ring).
  number_field q /\ subfield_generated q {} = q
  ==> ?g0. complex_embeddings q = {g0}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_REFL; NUMBER_FIELD_IMP_FIELD] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN REWRITE_TAC[]);;

let PRIME_IDEAL_RING_OF_NUM_COPRIME = prove
 (`!(q:A ring) p l1 l2.
  prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
  ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
  ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[NUMBER_RULE
     `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
  REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
   ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
     THEN
  UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
  ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN
  SUBGOAL_THEN
   `ring_1(ring_of_integers q:A ring) =
    ring_sub (ring_of_integers q)
     (ring_mul (ring_of_integers q) (ring_of_num q l1)
       (ring_of_num (ring_of_integers q) u))
     (ring_mul (ring_of_integers q) (ring_of_num q l2)
       (ring_of_num (ring_of_integers q) v))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[GSYM RING_OF_NUM_MUL; RING_OF_NUM_ADD; RING_OF_NUM_1; RING_OF_NUM;
      RING_1; RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r ==> ring_sub
      r (ring_add r x y) x = y`];
    ASM_SMT_TAC[IN_RING_IDEAL_SUB; IN_RING_IDEAL_RMUL; RING_OF_NUM]]);;

let DEDEKIND_VALUATION_RING_OF_NUM_DIVIDES = prove
 (`!(q:A ring) p l n m.
  number_field q /\
  prime_ideal (ring_of_integers q) p /\
  ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
  &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
  dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
  ==> l EXP n divides m`,
  (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
  (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
  (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
    THEN
  (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
    ASSUME_TAC THENL
    [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
      THEN
  (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
    [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
    ring)`
    ASSUME_TAC THENL
    [ASM_SMT_TAC[RING_OF_NUM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
      ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!k. ~(k = 0)
         ==> (ring_of_num q k IN p <=>
              &0 < dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q k:A))` ASSUME_TAC THENL
    [ASM_SMT_TAC[DEDEKIND_VALUATION_PRIME_IDEAL; I_THM]; ALL_TAC]) THEN
  (SUBGOAL_THEN
    `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
    ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
  (SUBGOAL_THEN
    `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
    ASSUME_TAC THENL
    [ASM_SMT_TAC[INT_LT_MUL]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `l divides m` MP_TAC THENL
    [ASM_MESON_TAC[PRIME_IDEAL_RING_OF_NUM_COPRIME; PRIME_COPRIME_EQ;
                   PRIME_IMP_NZ];
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
    THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  (REWRITE_TAC[EXP] THEN
   MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
  ASM_SMT_TAC[DEDEKIND_VALUATION_MUL; RING_OF_NUM; RING_OF_NUM_MUL; INT_OF_NUM_SUC]);;

let FINITE_ADELE_MAP_PADIC_INTEGRAL_IMP_INTEGER = prove
 (`!(q:A ring) p l c n.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\
  ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\
  finite_adele_map (ring_of_integers q,q) I
   (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
  IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
            {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   b})
           (ring_carrier(adic_completion_ring (ring_of_integers q) p))
  ==> integer(real_of_int c / &l pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 6 DISCH_TAC THEN
  MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
  SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~(m = 0) /\
        &n * dedekind_valuation (ring_of_integers q,q) I p
               (ring_of_num q l:A) <=
        dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
        ==> integer(&m / &l pow n)` ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
     [ASM_MESON_TAC[DEDEKIND_VALUATION_RING_OF_NUM_DIVIDES]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
     (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
    DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW; RING_OF_INT;
    RING_OF_NUM] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
    THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th; real_div;
    REAL_MUL_LNEG; INTEGER_NEG] THEN
  REWRITE_TAC[GSYM real_div] THEN
  (ASM_CASES_TAC `m = 0` THENL
    [ASM_SIMP_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[FIELD_DIV_EQ_0;
    RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
    DEDEKIND_VALUATION_NEG; PRIME_IMP_NZ]);;

let PRIME_IDEAL_RING_OF_NUM_PRIME_UNIQUE = prove
 (`!(q:A ring) p l1 l2.
  prime_ideal (ring_of_integers q) p /\
  prime l1 /\ ring_of_num q l1 IN p /\
  prime l2 /\ ring_of_num q l2 IN p
  ==> l1 = l2`,
  MESON_TAC[PRIME_IDEAL_RING_OF_NUM_COPRIME; DISTINCT_PRIME_COPRIME;
            PRIME_0]);;

let FIELD_DIV_SUB_DIV_CROSS = prove
 (`!(q:A ring) x x' y y'.
  field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
  y IN ring_carrier q /\ y' IN ring_carrier q /\
  ~(y = ring_0 q) /\ ~(y' = ring_0 q)
  ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
      ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                 (ring_mul q y y')`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`q:A ring`; `y:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `y':A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `y:A`] RING_INV) THEN
  MP_TAC(ISPECL [`q:A ring`; `y':A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (q:A ring) (y:A)`,`z:A`) THEN
  SPEC_TAC(`ring_inv (q:A ring) (y':A)`,`z':A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_HOMOMORPHISM_IMAGE_SUB_COMMON = prove
 (`!(r:B ring) (s:C ring) t y z.
  ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
  z IN ring_carrier s /\
  (?x. x IN ring_carrier s /\
       ring_sub s x y IN IMAGE t (ring_carrier r) /\
       ring_sub s x z IN IMAGE t (ring_carrier r))
  ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(RING_RULE
   `ring_sub s y z:C = ring_sub s (ring_sub s x z) (ring_sub s x y)`) THEN
  ASM_SMT_TAC[IN_SUBRING_SUB; SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF]);;

let RING_0_IN_IMAGE_FRACTIONATE = prove
 (`!r:A ring. ring_0(fraction_ring r) IN
  IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
  ASM_SMT_TAC[IN_IMAGE; RING_0; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_FRACTION_RING]);;

let NUMBER_FIELD_PADIC_SETTING = prove
 (`!(q:A ring) p.
        number_field q /\ prime_ideal (ring_of_integers q) p /\
        ~(p = {ring_0(ring_of_integers q)})
        ==> ring_monomorphism(ring_of_integers q,q) I /\
            dedekind_domain(ring_of_integers q) /\
            field_of_fractions(ring_of_integers q,q) I /\
            field q /\ ring_char q = 0 /\
            finite_extension(subfield_generated q {},q) I /\
            ring_homomorphism
             (adic_completion_ring (ring_of_integers q) p,
              fraction_ring(adic_completion_ring (ring_of_integers q) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
               {b | ring_regular
                     (adic_completion_ring (ring_of_integers q) p) b}) /\
            ring_homomorphism
             (q,fraction_ring(adic_completion_ring (ring_of_integers q) p))
             (\c. finite_adele_map (ring_of_integers q,q) I c p) /\
            !x. x IN ring_carrier q
                ==> finite_adele_map (ring_of_integers q,q) I x p IN
                    ring_carrier(fraction_ring
                      (adic_completion_ring (ring_of_integers q) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTION_RING; RING_OF_INTEGERS_FRACTION_FIELD] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM; ETA_AX;
      RING_OF_INTEGERS_FRACTION_FIELD; DEDEKIND_ADIC_COMPLETION_FIELD;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]]);;

let PADIC_STANDARD_CHARACTER_EQ_CEXP = prove
 (`!(q:A ring) p l a n x.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\
  ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\
  x IN ring_carrier(fraction_ring
          (adic_completion_ring (ring_of_integers q) p)) /\
  ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
   (finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
  IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
            {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   b})
           (ring_carrier(adic_completion_ring (ring_of_integers q) p))
  ==> padic_standard_character q p x =
      cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PADIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
   (map BETA_RULE (mapfilter (MATCH_MP RING_HOMOMORPHISM_SUB) ths))) THEN
  (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                     THEN
  (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF]) THEN
  SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
     (fun th -> REWRITE_TAC[th]) THENL
  [ASM_SMT_TAC[PRIME_IDEAL_RING_OF_NUM_PRIME_UNIQUE];
  MATCH_MP_TAC SELECT_UNIQUE THEN
  (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[]]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  (REWRITE_TAC[CEXP_EQ] THEN
    EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
  (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
    COMPLEX_RING]) THEN
  MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                   `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
           FINITE_ADELE_MAP_PADIC_INTEGRAL_IMP_INTEGER) THEN
  ANTS_TAC THENL
  [ASM_SMT_TAC[FIELD_DIV_SUB_DIV_CROSS; RING_OF_INT; RING_OF_INT_SUB; RING_OF_INT_MUL;
    RING_OF_INT_OF_NUM; RING_OF_NUM_EXP; RING_POW_ADD;
    RING_DIV; RING_HOMOMORPHISM_IMAGE_SUB_COMMON];
  (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_FIELD
     `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
       / w`) THEN
  ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_LOCAL_AT_L = prove
 (`!(q:A ring) p l b v.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p
  ==> padic_standard_character q p
       (finite_adele_map (ring_of_integers q,q) I
         (ring_div q (ring_of_int q b) (ring_of_num q (l EXP v))) p) =
      cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int b / &l pow v))`,
  ASM_SMT_TAC[NUMBER_FIELD_PADIC_SETTING; PADIC_STANDARD_CHARACTER_EQ_CEXP;
    RING_OF_NUM_EXP; RING_SUB_REFL; RING_DIV; RING_OF_INT; RING_OF_NUM;
    RING_0_IN_IMAGE_FRACTIONATE]);;

let FINITE_ADELE_MAP_RATIONAL_PADIC_INTEGRAL = prove
 (`!(q:A ring) p l m d.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\
  ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\ coprime(l,d)
  ==> finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q m) (ring_of_num q d)) p
      IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                {b | ring_regular (adic_completion_ring (ring_of_integers q)
                  p)
                       b})
               (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
  (SUBGOAL_THEN `~(l = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ; COPRIME_0; PRIME_1]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_monomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!k. ~(k = 0) ==> ring_of_num q k IN
    ring_carrier(ring_of_integers q) /\
                    ~(ring_of_num q k = ring_0(ring_of_integers (q:A ring)))`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_NUM; ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
       SUBRING_GENERATED]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!k. ~(k = 0) ==> &0 <= dedekind_valuation (ring_of_integers
    q,q) I p
                                       (ring_of_num q k:A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_IMAGE; I_THM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                          (ring_of_num q d:A))` ASSUME_TAC THENL
     [ASM_SMT_TAC[DEDEKIND_VALUATION_PRIME_IDEAL; I_THM; PRIME_IDEAL_RING_OF_NUM_COPRIME];
       ALL_TAC]) THEN
  (ASM_SIMP_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM;
     DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_OF_INT; RING_OF_NUM]) THEN
  (DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `m:int` INT_IMAGE)
    THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG]) THEN
  ASM_SMT_TAC[ring_monomorphism; FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_OF_NUM;
    DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_NEG]);;

let RING_HOMOMORPHISM_IMAGE_IN_CARRIER = prove
 (`!r s (f:A->B) x.
  ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
  ==> x IN ring_carrier s`,
  REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]);;

let PRIME_IDEAL_RING_OF_NUM_PRIME_EXISTS = prove
 (`!(q:A ring) p.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
  ==> ?l. prime l /\ ring_of_num q l IN p`,
  REPEAT STRIP_TAC THEN
  (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
      ALL_TAC]) THEN
  ASM_SMT_TAC[ring_of_integers; SUBRING_GENERATED; IDEAL_GENERATED_INC; RING_OF_NUM;
    RING_OF_NUM_SUBRING_GENERATED]);;

let PADIC_STANDARD_CHARACTER_EQ_1_INTEGRAL = prove
 (`!(q:A ring) p x.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\
  ~(p = {ring_0(ring_of_integers q)}) /\
  x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
            {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   b})
           (ring_carrier(adic_completion_ring (ring_of_integers q) p))
  ==> padic_standard_character q p x = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PRIME_IDEAL_RING_OF_NUM_PRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`; `0`; `x:adic_number`]
   PADIC_STANDARD_CHARACTER_EQ_CEXP) THEN
  REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO;
              CEXP_0] THEN
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div; RING_INV_1;
    RING_MUL_LZERO; RING_1; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_IMAGE_IN_CARRIER;
    RING_SUB_RZERO; NUMBER_FIELD_PADIC_SETTING]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_PRIME_OVER = prove
 (`!(q:A ring) l.
  number_field q /\ subfield_generated q {} = q /\ prime l
  ==> ?p0. prime_ideal (ring_of_integers q) p0 /\
           ~(p0 = {ring_0(ring_of_integers q)}) /\ ring_of_num q l IN p0 /\
           !p. prime_ideal (ring_of_integers q) p /\
               ~(p = {ring_0(ring_of_integers q)}) /\ ring_of_num q l IN p
               ==> p = p0`,
  (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers q) P /\ ~(P = {ring_0(ring_of_integers
       (q:A ring))}) <=>
          ?p. prime p /\ P = ideal_generated (ring_of_integers q) {ring_of_num
            q p}`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL; NUMBER_FIELD_IMP_FIELD;
       number_field; ring_of_integers; SUBRING_GENERATED];
      ALL_TAC]) THEN
  (SUBGOAL_THEN
     `!p. ring_of_num (q:A ring) p IN ideal_generated (ring_of_integers q)
       {ring_of_num q p}`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_of_integers; IDEAL_GENERATED_INC; IN_SING; NOT_IN_EMPTY;
       SING_SUBSET; EMPTY_SUBSET; RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED];
      ALL_TAC]) THEN
  ASM_SMT_TAC[PRIME_IDEAL_RING_OF_NUM_PRIME_UNIQUE]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_PRIME_POWER = prove
 (`!(q:A ring) b l v.
  number_field q /\ subfield_generated q {} = q /\ prime l
  ==> rational_adelic_character q
       (adele_map q (ring_div q (ring_of_int q b) (ring_of_num q (l EXP v))))
         =
      Cx(&1)`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_COMPLEX_EMBEDDINGS_SING)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    SUBGOAL_THEN `ring_homomorphism(q,complex_ring) (g0:A->complex)`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g0:A->complex` o REWRITE_RULE[EXTENSION])
       THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l EXP v = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[EXP_EQ_0; PRIME_0]; ALL_TAC]) THEN
  (ASM_SIMP_TAC[adele_map; rational_adelic_character; infinite_adele_map; CPRODUCT_SING;
     RESTRICTION; IN_SING; RATIONAL_ADELIC_CHARACTER_PRINCIPAL_ARCH; RE_CX]) THEN
  (MP_TAC(SPEC_ALL RATIONAL_ADELIC_CHARACTER_PRINCIPAL_PRIME_OVER)
   THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
     `cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character q p
              (finite_adele_map (ring_of_integers q,q) I
                (ring_div (q:A ring) (ring_of_int q b) (ring_of_num q (l EXP
                  v))) p)) =
      cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int b / &l pow v))`
     SUBST1_TAC THENL
  [(TRANS_TAC EQ_TRANS `cproduct {p0:A->bool} (\p. padic_standard_character q p
      (finite_adele_map (ring_of_integers q,q) I (ring_div (q:A ring) (ring_of_int q b)
      (ring_of_num q (l EXP v))) p))` THEN
    CONJ_TAC) THENL
  [(REWRITE_TAC[cproduct] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_SUPERSET MONOIDAL_COMPLEX_MUL) THEN
    REWRITE_TAC[NEUTRAL_COMPLEX_MUL; SING_SUBSET; IN_ELIM_THM;
                IN_SING] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_STANDARD_CHARACTER_EQ_1_INTEGRAL
      THEN ASM_REWRITE_TAC[])
      THEN
  (MP_TAC(SPEC_ALL PRIME_IDEAL_RING_OF_NUM_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l':num` STRIP_ASSUME_TAC)
      THEN
    MATCH_MP_TAC FINITE_ADELE_MAP_RATIONAL_PADIC_INTEGRAL THEN
    EXISTS_TAC `l':num` THEN ASM_REWRITE_TAC[]) THEN
  ASM_SMT_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; COPRIME_REXP];
  (REWRITE_TAC[CPRODUCT_SING] THEN
    MATCH_MP_TAC RATIONAL_ADELIC_CHARACTER_PRINCIPAL_LOCAL_AT_L THEN ASM_REWRITE_TAC[])];
  (REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM CEXP_ADD] THEN
    MATCH_MP_TAC(MESON[CEXP_0] `!z. z = Cx(&0) ==> cexp z = Cx(&1)`) THEN
    CONV_TAC COMPLEX_RING)]);;

let FIELD_DIV_ADD_DIV_CROSS = prove
 (`!q:A ring a b u v. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
  u IN ring_carrier q /\ v IN ring_carrier q /\ ~(u = ring_0 q) /\ ~(v =
    ring_0 q)
  ==> ring_div q (ring_add q (ring_mul q a v) (ring_mul q b u)) (ring_mul q u
    v) =
      ring_add q (ring_div q a u) (ring_div q b v)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`q:A ring`; `u:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `v:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `u:A`] RING_INV) THEN
  MP_TAC(ISPECL [`q:A ring`; `v:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (q:A ring) (u:A)`,`u':A`) THEN
  SPEC_TAC(`ring_inv (q:A ring) (v:A)`,`v':A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let REAL_DIV_ADD_DIV_CROSS = prove
 (`!a b u v. ~(u = &0) /\ ~(v = &0) ==> (a * v + b * u) / (u * v) = a / u + b
   / v`,
  CONV_TAC REAL_FIELD);;

let FIELD_EQ_DIV_LMUL = prove
 (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
  x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q b x = a
  ==> x = ring_div q a b`,
  FIELD_TAC);;

let FIELD_EQ_DIV_NEG_LMUL = prove
 (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
  x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q (ring_neg q b) x = a
  ==> x = ring_div q (ring_neg q a) b`,
  FIELD_TAC);;

let PRIME_NUMBER_FIELD_RATIONAL_FRACTION = prove
 (`!(q:A ring) x.
  number_field q /\ subfield_generated q {} = q /\ x IN ring_carrier q
  ==> ?m d. ~(d = 0) /\ x = ring_div q (ring_of_int q m) (ring_of_num q d)`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
  (SUBGOAL_THEN `!m n. ~(ring_of_int q n = ring_0 q) /\
                        ring_mul q (ring_of_int q n) x = ring_of_int q m
                        ==> ?m' d. ~(d = 0) /\
                                   (x:A) = ring_div q (ring_of_int q m')
                                     (ring_of_num q d)`
     ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `n:int`
        INT_IMAGE) THEN
      ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; FIELD_EQ_DIV_LMUL; RING_OF_INT;
        FIELD_EQ_DIV_NEG_LMUL];
      ALL_TAC]) THEN
  (FIRST_ASSUM(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [field_of_fractions]) THEN
                  ASM_REWRITE_TAC[]) THEN
  (MP_TAC(ISPEC `q:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (ASM_SIMP_TAC[IN_ELIM_THM; IN_UNIV; I_THM; ring_of_integers; SUBRING_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n1:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n2:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`n2:int`; `n1:int`] THEN ASM_REWRITE_TAC[]));;

let EXP_FACTOR_NOT_DIVIDES = prove
 (`!l d. 2 <= l /\ ~(d = 0) ==> ?v e. d = l EXP v * e /\ ~(l divides e)`,
  ASM_SMT_TAC[INDEX_DECOMPOSITION]);;

let FIELD_DIV_SUB_DIV_MUL_PARTIAL = prove
 (`!(q:A ring) mm ll ee ss tt.
  field q /\ mm IN ring_carrier q /\ ll IN ring_carrier q /\ ee IN
    ring_carrier q /\
  ss IN ring_carrier q /\ tt IN ring_carrier q /\ ~(ll = ring_0 q) /\ ~(ee =
    ring_0 q) /\
  ring_mul q ee ss = ring_add q (ring_mul q ll tt) (ring_1 q)
  ==> ring_sub q (ring_div q mm (ring_mul q ll ee)) (ring_div q (ring_mul q mm
    ss) ll) =
      ring_div q (ring_neg q (ring_mul q mm tt)) ee`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`q:A ring`; `ll:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `ee:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `ll:A`] RING_INV) THEN
  MP_TAC(ISPECL [`q:A ring`; `ee:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (q:A ring) (ll:A)`,`ll':A`) THEN
  SPEC_TAC(`ring_inv (q:A ring) (ee:A)`,`ee':A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_HOMOMORPHISM_IMAGE_SUB_ADD = prove
 (`!(r:B ring) (s:C ring) f x u y v.
  ring_homomorphism(r,s) f /\
  x IN ring_carrier s /\ u IN ring_carrier s /\
  y IN ring_carrier s /\ v IN ring_carrier s /\
  ring_sub s x u IN IMAGE f (ring_carrier r) /\
  ring_sub s y v IN IMAGE f (ring_carrier r)
  ==> ring_sub s (ring_add s x y) (ring_add s u v) IN IMAGE f (ring_carrier
    r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(RING_RULE
   `ring_sub s (ring_add s x y) (ring_add s u v):C =
    ring_add s (ring_sub s x u) (ring_sub s y v)`) THEN
  ASM_SMT_TAC[IN_SUBRING_ADD; SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF]);;

let RING_HOMOMORPHISM_IMAGE_SUB_TRANS = prove
 (`!(r:B ring) (s:C ring) f x u w.
  ring_homomorphism(r,s) f /\
  x IN ring_carrier s /\ u IN ring_carrier s /\ w IN ring_carrier s /\
  ring_sub s x u IN IMAGE f (ring_carrier r) /\
  ring_sub s u w IN IMAGE f (ring_carrier r)
  ==> ring_sub s x w IN IMAGE f (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(RING_RULE
   `ring_sub s x w:C = ring_add s (ring_sub s x u) (ring_sub s u w)`) THEN
  ASM_SMT_TAC[IN_SUBRING_ADD; SUBRING_OF_HOMOMORPHIC_IMAGE; CARRIER_SUBRING_OF]);;

let RATIONAL_PADIC_APPROXIMATION = prove
 (`!(q:A ring) p l x.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\ x IN ring_carrier q
  ==> ?a n. ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q)
    p))
             (finite_adele_map (ring_of_integers q,q) I x p)
             (finite_adele_map (ring_of_integers q,q) I
               (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
                 p)
            IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
              q) p)
                 {b | ring_regular (adic_completion_ring (ring_of_integers q)
                   p) b})
                (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PADIC_SETTING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
      THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
  (MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_RATIONAL_FRACTION) THEN ASM_REWRITE_TAC[]
    THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
      ASSUME_TAC SUBST_ALL_TAC)))) THEN
  (MP_TAC(SPEC_ALL EXP_FACTOR_NOT_DIVIDES) THEN
   ASM_SIMP_TAC[PRIME_GE_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2
      SUBST_ALL_TAC ASSUME_TAC)))) THEN
  (RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    SUBGOAL_THEN `coprime(l,e) /\ coprime(e,l EXP v)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_REXP; COPRIME_SYM]; ALL_TAC])
       THEN
  (MP_TAC(SPECL [`e:num`; `l EXP v`] BEZOUT_ADD_STRONG) THEN ASM_REWRITE_TAC[]
    THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN
      `t:num`
      STRIP_ASSUME_TAC)))) THEN
  (SUBGOAL_THEN `g = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[coprime]; ALL_TAC])
    THEN
  (MAP_EVERY EXISTS_TAC [`m * &s:int`; `v:num`] THEN
    ASSUM_LIST(fun ths -> ASM_SIMP_TAC
     (RING_DIV::RING_OF_INT::RING_OF_NUM::RING_POW::
      map (GSYM o BETA_RULE) (mapfilter (MATCH_MP RING_HOMOMORPHISM_SUB) ths)))) THEN
  (SUBGOAL_THEN `ring_sub q (ring_div q (ring_of_int q m) (ring_of_num q (l
    EXP v * e)))
                    (ring_div q (ring_of_int q (m * &s)) (ring_pow q
                      (ring_of_num q l) v)) =
                  ring_div q (ring_of_int q (--(m * &t))) (ring_of_num (q:A
                    ring) e)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; RING_OF_INT_MUL; RING_OF_INT_NEG;
       RING_OF_INT_OF_NUM; FIELD_DIV_SUB_DIV_MUL_PARTIAL; RING_OF_INT;
       RING_OF_NUM_ADD; RING_OF_NUM_1];
      ASM_SIMP_TAC[FINITE_ADELE_MAP_RATIONAL_PADIC_INTEGRAL]]));;

let PADIC_FIELD_RATIONAL_APPROXIMATION = prove
 (`!(q:A ring) p l x.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
  prime l /\ ring_of_num q l IN p /\
  x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q) p))
  ==> ?a n. ring_sub
             (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
             (finite_adele_map (ring_of_integers q,q) I
               (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
               p) IN
            IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                    {b | ring_regular
                          (adic_completion_ring (ring_of_integers q) p) b})
                  (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?x0. x0 IN ring_carrier q /\
         ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p))
          x (finite_adele_map (ring_of_integers q,q) I x0 p) IN
         IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {b | ring_regular
                       (adic_completion_ring (ring_of_integers q) p) b})
               (ring_carrier(adic_completion_ring (ring_of_integers q)
                 (p:A->bool)))`
  (X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_APPROX; NUMBER_FIELD_PADIC_SETTING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `x0:A`]
         RATIONAL_PADIC_APPROXIMATION) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IMAGE_SUB_TRANS; RING_DIV; RING_POW; RING_OF_INT;
    RING_OF_NUM; NUMBER_FIELD_PADIC_SETTING]);;

let PADIC_STANDARD_CHARACTER_ADD = prove
 (`!(q:A ring) p x y.
  number_field q /\ subfield_generated q {} = q /\
  prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
  x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
    p)) /\
  y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
    p))
  ==> padic_standard_character q p
        (ring_add (fraction_ring(adic_completion_ring (ring_of_integers q) p))
          x y) =
      padic_standard_character q p x * padic_standard_character q p y`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL PRIME_IDEAL_RING_OF_NUM_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_PADIC_SETTING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_RING_OF_NUM_EQ_0) THEN
  (MP_TAC(SPEC_ALL PADIC_FIELD_RATIONAL_APPROXIMATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_TAC `n1:num`)) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `y:adic_number`]
           PADIC_FIELD_RATIONAL_APPROXIMATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:int` (X_CHOOSE_TAC `n2:num`))) THEN
  (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `a1:int`; `n1:num`;
                  `x:adic_number`] PADIC_STANDARD_CHARACTER_EQ_CEXP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[PADIC_STANDARD_CHARACTER_EQ_CEXP]) THEN
  (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
      `(a1:int) * &l pow n2 + a2 * &l pow n1`; `n1 + n2:num`;
      `ring_add (fraction_ring(adic_completion_ring (ring_of_integers q)
        (p:A->bool))) x y`] PADIC_STANDARD_CHARACTER_EQ_CEXP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC]) THENL
  [ASM_SIMP_TAC[RING_ADD] THEN
  (SUBGOAL_THEN `ring_div q (ring_of_int q ((a1:int) * &l pow n2 + a2 * &l pow
    n1))
                    (ring_pow q (ring_of_num q l) (n1 + n2)) =
                  ring_add q (ring_div q (ring_of_int q a1) (ring_pow q
                    (ring_of_num q l) n1))
                    (ring_div q (ring_of_int q a2) (ring_pow q (ring_of_num
                      (q:A ring) l) n2))`
     SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_OF_NUM_EXP; INT_OF_NUM_POW; RING_OF_INT_ADD; RING_OF_INT_MUL;
       RING_OF_INT_OF_NUM; EXP_ADD; RING_OF_NUM_MUL; FIELD_DIV_ADD_DIV_CROSS; RING_OF_INT;
       EXP_EQ_0; PRIME_IMP_NZ];
      ALL_TAC]) THEN
  ASM_SMT_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM; RING_POW; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_IMAGE_SUB_ADD];
  (REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
      REAL_POW_ADD] THEN MATCH_MP_TAC REAL_DIV_ADD_DIV_CROSS THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ])]);;

let FINITE_ADELE_RING_COMPONENT_CARRIER = prove
 (`!(r:A ring) a P.
        a IN ring_carrier(finite_adele_ring r) /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> a P IN ring_carrier(fraction_ring(adic_completion_ring r P))`,
  ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product]);;

let RATIONAL_ADELIC_CHARACTER_ADD = prove
 (`!(q:A ring) x y.
  number_field q /\ subfield_generated q {} = q /\
  x IN ring_carrier(adele_ring q) /\ y IN ring_carrier(adele_ring q)
  ==> rational_adelic_character q (ring_add (adele_ring q) x y) =
      rational_adelic_character q x * rational_adelic_character q y`,
  (GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`z1:(A->complex)->complex`; `a1:finite_adele`;
      `z2:(A->complex)->complex`; `a2:finite_adele`] THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; rational_adelic_character] THEN
    STRIP_TAC) THEN
  (MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_COMPLEX_EMBEDDINGS_SING)
   THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`)) THEN
  (ASSUME_TAC(ISPEC `ring_of_integers(q:A ring)`
      FINITE_ADELE_RING_COMPONENT_CARRIER) THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier(finite_adele_ring(ring_of_integers q))
          ==> FINITE {p | prime_ideal (ring_of_integers q) p /\
                          ~(p = {ring_0(ring_of_integers q)}) /\
                          ~(padic_standard_character q p
                             ((a:finite_adele) p) = Cx(&1))}` ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN
      ASM_SMT_TAC[PADIC_STANDARD_CHARACTER_EQ_1_INTEGRAL];
      ALL_TAC]) THEN
  (SUBGOAL_THEN
     `cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character q p
              (ring_add (finite_adele_ring (ring_of_integers (q:A ring))) a1
                a2 p)) =
      cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character (q:A ring) p ((a1:finite_adele) p)) *
      cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character (q:A ring) p ((a2:finite_adele) p))`
     SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character (q:A ring) p ((a1:finite_adele) p) *
               padic_standard_character (q:A ring) p ((a2:finite_adele) p))`
                 THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION;
          PADIC_STANDARD_CHARACTER_ADD];
        REWRITE_TAC[cproduct] THEN
        MATCH_MP_TAC(MATCH_MP ITERATE_OP_GEN MONOIDAL_COMPLEX_MUL) THEN
        ASM_SIMP_TAC[support; NEUTRAL_COMPLEX_MUL; IN_ELIM_THM; GSYM CONJ_ASSOC]];
      ALL_TAC]) THEN
  (ASM_REWRITE_TAC[CPRODUCT_SING; INFINITE_ADELE_RING; RESTRICTION; IN_SING; RE_ADD;
     CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD; COMPLEX_MUL_AC]));;

let RATIONAL_ADELIC_CHARACTER_ADELE_MAP_ADD = prove
 (`!(q:A ring) x y.
  number_field q /\ subfield_generated q {} = q /\
  x IN ring_carrier q /\ y IN ring_carrier q
  ==> rational_adelic_character q (adele_map q (ring_add q x y)) =
      rational_adelic_character q (adele_map q x) *
      rational_adelic_character q (adele_map q y)`,
  ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_ADELE_MAP;
    RING_HOMOMORPHISM_ADD; RATIONAL_ADELIC_CHARACTER_ADD; RING_HOMOMORPHISM_IN_CARRIER]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_B_FIELD = prove
 (`!q:A ring a u w x y.
  field q /\ a IN ring_carrier q /\ u IN ring_carrier q /\
  w IN ring_carrier q /\ x IN ring_carrier q /\ y IN ring_carrier q /\
  ~(x = ring_0 q) /\ ~(y = ring_0 q)
  ==> ring_div q (ring_mul q a (ring_add q (ring_mul q u y) (ring_mul q w x)))
                 (ring_mul q x y) =
      ring_add q (ring_div q (ring_mul q a u) x) (ring_div q (ring_mul q a w)
        y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`q:A ring`; `x:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `y:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`q:A ring`; `x:A`] RING_INV) THEN
  MP_TAC(ISPECL [`q:A ring`; `y:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv (q:A ring) (x:A)`,`x':A`) THEN
  SPEC_TAC(`ring_inv (q:A ring) (y:A)`,`y':A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_SPLIT = prove
 (`!(q:A ring) m L e u w.
  number_field q /\ ~(L = 0) /\ ~(e = 0) /\
  u * &e + w * &L = &1
  ==> ring_div q (ring_of_int q m) (ring_of_num q (L * e)) =
      ring_add q (ring_div q (ring_of_int q (m * u)) (ring_of_num q L))
                 (ring_div q (ring_of_int q (m * w)) (ring_of_num q e))`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NUMBER_FIELD_RING_OF_NUM_EQ_0;
    RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_MUL_RID;
    RING_OF_INT; RING_OF_NUM_MUL; RATIONAL_ADELIC_CHARACTER_PRINCIPAL_B_FIELD]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL_REDUCE = prove
 (`!(q:A ring).
  number_field q /\ subfield_generated q {} = q /\
  (!b l v. prime l
           ==> rational_adelic_character q
                (adele_map q (ring_div q (ring_of_int q b)
                               (ring_of_num q (l EXP v)))) = Cx(&1))
  ==> !x. x IN ring_carrier q
          ==> rational_adelic_character q (adele_map q x) = Cx(&1)`,
  (REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_RATIONAL_FRACTION) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `d:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    POP_ASSUM MP_TAC THEN SPEC_TAC(`m:int`,`m:int`) THEN SPEC_TAC(`d:num`,
      `d:num`)) THEN
  (MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `d = 1` THENL
     [ASM_SMT_TAC[PRIME_2];
      ALL_TAC]) THEN
  (MP_TAC(SPEC `d:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL EXP_FACTOR_NOT_DIVIDES) THEN
      ASM_SIMP_TAC[PRIME_GE_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM])) THEN
  (SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[EXP];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `e < l EXP v * e` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `e = 1 * e`] THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
      ASM_SMT_TAC[];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `coprime(l,e) /\ coprime(e,l EXP v)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_REXP; COPRIME_SYM]; ALL_TAC]
       THEN
    MP_TAC(SPECL [`e:num`; `l EXP v`] BEZOUT_ADD_STRONG) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN
      `t:num`
      STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `g = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[coprime];
      ALL_TAC]) THEN
  (MP_TAC(ISPECL [`q:A ring`; `m:int`; `l EXP v`; `e:num`; `&s:int`;
    `--(&t):int`]
      RATIONAL_ADELIC_CHARACTER_PRINCIPAL_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[INT_OF_NUM_MUL];
      DISCH_THEN SUBST1_TAC]) THEN
  ASM_SMT_TAC[RATIONAL_ADELIC_CHARACTER_ADELE_MAP_ADD; RING_DIV; RING_OF_INT; RING_OF_NUM;
    COMPLEX_MUL_LID]);;

let RATIONAL_ADELIC_CHARACTER_PRINCIPAL =
  prove
   (`!(q:A ring) a.
    number_field q /\ subfield_generated q {} = q /\
    a IN ring_carrier q
    ==> rational_adelic_character q (adele_map q a) = Cx(&1)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RATIONAL_ADELIC_CHARACTER_PRINCIPAL_REDUCE;
      RATIONAL_ADELIC_CHARACTER_PRINCIPAL_PRIME_POWER]);;

let ADELIC_ADDITIVE_CHARACTER_STANDARD_ARCH_CONT = prove
 (`!(q:A ring). number_field q /\ subfield_generated q {} = q
  ==> continuous_map (infinite_adele_topology q,euclidean)
       (\z. cproduct (complex_embeddings q)
              (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_COMPLEX_EMBEDDINGS_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
  ASM_REWRITE_TAC[CPRODUCT_SING; infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
  SUBGOAL_THEN
   `(\z:(A->complex)->complex. cexp(Cx(&2 * pi) * ii * Cx(Re(z g0)))) =
    (cexp o (\w. (Cx(&2 * pi) * ii) * (Cx o Re) w)) o (\z. z g0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; CONTINUOUS_MAP_EUCLIDEAN;
    SUBTOPOLOGY_UNIV; CONTINUOUS_ON_COMPOSE; CONTINUOUS_ON_CEXP;
    CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_CX_RE]);;

let ADELIC_ADDITIVE_CHARACTER_STANDARD_FIN_CONT = prove
 (`!(q:A ring). number_field q /\ subfield_generated q {} = q
  ==> continuous_map (finite_adele_topology (ring_of_integers q),euclidean)
       (\a. cproduct {p | prime_ideal (ring_of_integers q) p /\
                          ~(p = {ring_0(ring_of_integers q)})}
              (\p. padic_standard_character q p (a p)))`,
  (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers(q:A ring))` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    ASSUME_TAC(ISPEC `ring_of_integers(q:A ring)`
      FINITE_ADELE_RING_COMPONENT_CARRIER) THEN
    MP_TAC(ISPEC `ring_of_integers(q:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
      THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
     `!a i. a IN ring_carrier(finite_adele_ring(ring_of_integers q)) /\
            i IN integral_finite_adeles(ring_of_integers q)
            ==> cproduct {p | prime_ideal (ring_of_integers q) p /\
                              ~(p = {ring_0(ring_of_integers q)})}
                  (\p. padic_standard_character q p
                        (ring_add (finite_adele_ring(ring_of_integers q)) a i
                          p)) =
                cproduct {p | prime_ideal (ring_of_integers q) p /\
                              ~(p = {ring_0(ring_of_integers q)})}
                  (\p. padic_standard_character (q:A ring) p
                        ((a:finite_adele)
                          p))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `(i:finite_adele) IN
        ring_carrier(finite_adele_ring(ring_of_integers (q:A ring)))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[PADIC_STANDARD_CHARACTER_ADD] THEN
      MATCH_MP_TAC(COMPLEX_RING `y = Cx(&1) ==> x * y = x`) THEN
      ASM_SMT_TAC[PADIC_STANDARD_CHARACTER_EQ_1_INTEGRAL; integral_finite_adeles;
        IN_CARTESIAN_PRODUCT];
      ALL_TAC]) THEN
  (REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC `a:finite_adele` THEN
      STRIP_TAC THEN
    EXISTS_TAC
     `left_coset (ring_additive_group(finite_adele_ring(ring_of_integers (q:A
       ring))))
       (a:finite_adele)
       (integral_finite_adeles(ring_of_integers q))`) THEN
  (CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; OPEN_IN_INTEGRAL_FINITE_ADELES;
       RING_ADDITIVE_GROUP; TOPOLOGICAL_RING_FINITE_ADELE_RING;
       TOPOLOGICAL_RING_ADDITIVE_GROUP];
      ALL_TAC]) THEN
  (CONJ_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; RING_ADDITIVE_GROUP; RING_ADD_RZERO];
      ALL_TAC]) THEN
  (REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE;
    RING_ADDITIVE_GROUP;
                IN_ELIM_THM] THEN
    X_GEN_TAC `i:finite_adele` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN
     `(i:finite_adele) IN
      ring_carrier(finite_adele_ring(ring_of_integers (q:A ring)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[RING_ADD]]));;

let ADELIC_ADDITIVE_CHARACTER_STANDARD_CHAR_CONT = prove
 (`!(q:A ring). number_field q /\ subfield_generated q {} = q
  ==> continuous_map (adele_topology q,euclidean) (rational_adelic_character
    q)`,
  (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `rational_adelic_character (q:A ring) =
      (\x. ring_mul complex_ring (FST x) (SND x)) o
      (\x. ((\z. cproduct (complex_embeddings q)
                   (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g))))) o FST) x,
           ((\a. cproduct {p | prime_ideal (ring_of_integers q) p /\
                               ~(p = {ring_0(ring_of_integers q)})}
                   (\p. padic_standard_character q p (a p))) o SND) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM;
       rational_adelic_character;
                  COMPLEX_RING_CLAUSES];
      ALL_TAC]) THEN
  (MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (euclidean:complex topology) (euclidean:complex
      topology)` THEN
    CONJ_TAC THENL
     [ALL_TAC; MP_TAC TOPOLOGICAL_RING_COMPLEX_RING THEN
       SIMP_TAC[topological_ring]]) THEN
  (REWRITE_TAC[CONTINUOUS_MAP_PAIRED; adele_topology; ETA_AX] THEN CONJ_TAC
    THENL
     [ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST;
        ADELIC_ADDITIVE_CHARACTER_STANDARD_ARCH_CONT];
      ALL_TAC]) THEN
  (MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (q:A ring))` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_SND; ADELIC_ADDITIVE_CHARACTER_STANDARD_FIN_CONT]));;

let PRIME_NUMBER_FIELD_PRIME_SUBFIELD = prove
 (`!k:A ring. number_field k
  ==> field_extension(subfield_generated k {},k) I /\
      ring_homomorphism(subfield_generated k {},k) I /\
      ring_carrier(subfield_generated k {}) SUBSET ring_carrier k /\
      ~(extension_degree(subfield_generated k {},k) I = 0) /\
      number_field (subfield_generated k {}) /\
      subfield_generated (subfield_generated k {}) {} =
      subfield_generated k {}`,
  ASM_SMT_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
    FIELD_EXTENSION_SUBFIELD_GENERATED;
    NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET; COMPLEX_EMBEDDINGS_HAS_SIZE;
    COMPLEX_EMBEDDINGS_NONEMPTY; HAS_SIZE_0]);;

let INFINITE_FINITE_ADELE_MAP_0 = prove
 (`!r:A ring. number_field r
     ==> infinite_adele_map r (ring_0 r) = ring_0(infinite_adele_ring r) /\
         finite_adele_map (ring_of_integers r,r) I (ring_0 r) =
         ring_0(finite_adele_ring(ring_of_integers r))`,
  ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism; RING_HOMOMORPHISM_0;
    adele_map; adele_ring; PROD_RING]);;

let STANDARD_ADELIC_CHARACTER_INFINITE =
  prove
   (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> standard_adelic_character k
          (z,ring_0(finite_adele_ring(ring_of_integers k))) =
         cexp(Cx(&2 * pi) * ii *
              Cx(sum (complex_embeddings k) (\g. Re(z g))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[standard_adelic_character] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    (MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_PRIME_SUBFIELD) THEN
     ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    SUBGOAL_THEN
     `SND(adelic_trace (q,k) (I:A->A)
           (z,ring_0(finite_adele_ring(ring_of_integers k)))) =
      ring_0(finite_adele_ring(ring_of_integers q))`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[adele_map; INFINITE_FINITE_ADELE_MAP_0; adelic_trace;
       ADELIC_TRACE_PRINCIPAL; RING_0; ALGEBRA_TRACE_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character q p
              (ring_0(finite_adele_ring(ring_of_integers (q:A ring))) p)) =
      Cx(&1)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[CPRODUCT_EQ_1; PADIC_STANDARD_CHARACTER_EQ_1_INTEGRAL;
        FINITE_ADELE_RING; RESTRICTION; RING_0_IN_IMAGE_FRACTIONATE];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_COMPLEX_EMBEDDINGS_SING)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (q,k,complex_ring) (I:A->A,g0) =
      complex_embeddings k`
     ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM; I_THM] THEN
      X_GEN_TAC `f:A->complex` THEN EQ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `RESTRICTION (ring_carrier q) (f:A->complex) IN
                    complex_embeddings q` MP_TAC THENL
       [REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
        EXISTS_TAC `(f:A->complex) o (I:A->A)` THEN
        ASM_SMT_TAC[RESTRICTION; o_THM; I_THM; RING_HOMOMORPHISM_COMPOSE];
        ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    ASM_SMT_TAC[rational_adelic_character; COMPLEX_MUL_RID; CPRODUCT_SING;
      adelic_trace; RESTRICTION; RE_VSUM;
      FINITE_COMPLEX_EMBEDDINGS]);;

let ADELIC_ADDITIVE_CHARACTER_STANDARD_NONTRIVIAL = prove
 (`!k:A ring. number_field k
  ==> ?x. x IN ring_carrier(adele_ring k) /\ ~(standard_adelic_character k x =
    Cx(&1))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = inv(&2 * &(CARD(complex_embeddings(k:A ring))))` THEN
  EXISTS_TAC
   `(RESTRICTION (complex_embeddings(k:A ring)) (\g:A->complex. Cx c),
     ring_0(finite_adele_ring(ring_of_integers k)))` THEN
  SUBGOAL_THEN
   `RESTRICTION (complex_embeddings(k:A ring)) (\g:A->complex. Cx c) IN
    ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; IN_UNIV;
      RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[STANDARD_ADELIC_CHARACTER_INFINITE; adele_ring; PROD_RING;
               IN_CROSS; RING_0] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings(k:A ring))
        (\g. Re(RESTRICTION (complex_embeddings k) (\g:A->complex. Cx c) g)) =
    &1 / &2`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum (complex_embeddings(k:A ring)) (\g:A->complex. c)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION; RE_CX];
      ASM_SIMP_TAC[SUM_CONST; FINITE_COMPLEX_EMBEDDINGS] THEN
      EXPAND_TAC "c" THEN MATCH_MP_TAC(REAL_FIELD
       `~(n = &0) ==> n * inv(&2 * n) = &1 / &2`) THEN
      ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                   COMPLEX_EMBEDDINGS_NONEMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&2 * pi) * ii * Cx(&1 / &2) = ii * Cx pi` SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CEXP_II_PI; GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC);;

let ADELIC_ADDITIVE_CHARACTER_STANDARD =
  prove
   (`!k:A ring.
    number_field k
    ==> adelic_additive_character k (standard_adelic_character k) /\
        ?x. x IN ring_carrier(adele_ring k) /\
            ~(standard_adelic_character k x = Cx(&1))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD_NONTRIVIAL] THEN
    (SUBGOAL_THEN `standard_adelic_character (k:A ring) =
         rational_adelic_character (subfield_generated k {}) o
         adelic_trace (subfield_generated k {},k) I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; standard_adelic_character]; ALL_TAC])
         THEN
    REWRITE_TAC[adelic_additive_character; o_THM] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    (MP_TAC(SPEC_ALL PRIME_NUMBER_FIELD_PRIME_SUBFIELD) THEN
     ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    (SUBGOAL_THEN `!x. x IN ring_carrier(adele_ring k)
                        ==> adelic_trace(q,k) (I:A->A) x IN
                          ring_carrier(adele_ring q)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`]
         ADELIC_TRACE_CONTINUOUS) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
        ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE];
          ALL_TAC]) THEN
    ASM_SMT_TAC[ADELIC_TRACE_PRINCIPAL; RATIONAL_ADELIC_CHARACTER_PRINCIPAL;
      ALGEBRA_TRACE_NORM_IN_CARRIER; ADELIC_TRACE_ADD; RATIONAL_ADELIC_CHARACTER_ADD;
      RING_MONOMORPHISM_ADELE_MAP; ring_monomorphism; RING_HOMOMORPHISM_0; RING_0;
      CONTINUOUS_MAP_COMPOSE; ADELIC_TRACE_CONTINUOUS;
      ADELIC_ADDITIVE_CHARACTER_STANDARD_CHAR_CONT]);;
