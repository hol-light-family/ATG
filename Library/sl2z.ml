(* ========================================================================= *)
(* The modular group SL_2(Z).                                                *)
(*                                                                           *)
(* The modular group SL_2(Z): the generators S and T                         *)
(* (SL2_INTEGER_GENERATED_BY_S_T), reduction mod n onto SL_2(Z/nZ), the      *)
(* congruence subgroup Gamma_0(n) as a preimage, SL_N(Z/mnZ) = SL_N(Z/mZ) x  *)
(* SL_N(Z/nZ) for coprime m, n, the order of SL_2(Z/nZ), and the index of    *)
(* Gamma_0(n) in SL_2(Z) (INDEX_CONGRUENCE_SUBGROUP_0,                       *)
(* INDEX_CONGRUENCE_SUBGROUP_0_PRODUCT).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 57 theorems of this file are kept.  *)

needs "Algebra/linear_groups.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;

(* ------------------------------------------------------------------------- *)
(* The modular group SL_2(Z): generators, reduction mod n, and the index of  *)
(* Gamma_0(n).                                                               *)
(*                                                                           *)
(* The standard generators S = [0,-1;1,0] and T = [1,1;0,1] generate         *)
(* SL_2(Z), since they generate the transvections. Reduction                 *)
(* mod n maps SL_2(Z) onto SL_2(Z/nZ), and Gamma_0(n) is the preimage of the *)
(* upper triangular subgroup. By the Chinese remainder theorem SL_N(Z/mnZ)   *)
(* is isomorphic to SL_N(Z/mZ) x SL_N(Z/nZ) for coprime m and n, and         *)
(* counting the completions of unimodular rows gives the order of            *)
(* SL_2(Z/nZ) as n^3 * prod (1 - 1/p^2) over the primes p dividing n. So for *)
(* n > 0 the index of Gamma_0(n) in SL_2(Z) is n * prod (1 + 1/p).           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The standard generators S and T of SL_2(Z), and generation of SL_2(Z) by  *)
(* them: the group that they generate contains the transvections, which      *)
(* generate SL_N(Z) (Algebra/linear_groups.ml).                              *)
(* ------------------------------------------------------------------------- *)

let sl2_s = new_definition
 `sl2_s = ring_mat2 (&0) (-- &1) (&1) (&0):int^2^2`;;

let sl2_t = new_definition
 `sl2_t = ring_mat2 (&1) (&1) (&0) (&1):int^2^2`;;

(* ------------------------------------------------------------------------- *)
(* SL_2(Z) in the entries of ring_mat2 a b c d, and the congruence           *)
(* subgroups: IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2,                          *)
(* SPECIAL_LINEAR_GROUP_INTEGER_MAT2, congruence_subgroup_0,                 *)
(* congruence_subgroup_1, principal_congruence_subgroup,                     *)
(* IN_CONGRUENCE_SUBGROUP_0_MAT2, IN_CONGRUENCE_SUBGROUP_1_MAT2,             *)
(* IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2, CONGRUENCE_SUBGROUP_0,             *)
(* CONGRUENCE_SUBGROUP_1, CONGRUENCE_SUBGROUPS_SUBSET.                       *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2 = prove
 (`!a b c d.
        ring_mat2 a b c d IN
        group_carrier(special_linear_group integer_ring) <=>
        a * d - b * c = &1`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; INTEGER_RING; IN_UNIV;
              ring_sub; GSYM INT_SUB]);;

let SPECIAL_LINEAR_GROUP_INTEGER_MAT2 = prove
 (`group_id(special_linear_group integer_ring) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   (!a b c d.
        a * d - b * c = &1
        ==> group_inv(special_linear_group integer_ring) (ring_mat2 a b c d) =
            ring_mat2 d (--b) (--c) a) /\
   (!a b c d a' b' c' d'.
        group_mul(special_linear_group integer_ring)
         (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d'))`,
  ASM_SMT_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_RING;
    RING_MATRIX_MUL_MAT2; RING_MATRIX_INV_MAT2_DET_1; ring_sub; INT_SUB]);;

let congruence_subgroup_0 = new_definition
 `congruence_subgroup_0 n =
        {m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\
                     &n divides m$2$1}`;;

let congruence_subgroup_1 = new_definition
 `congruence_subgroup_1 n =
        {m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\
                     (m$1$1 == &1) (mod &n) /\ &n divides m$2$1 /\
                     (m$2$2 == &1) (mod &n)}`;;

let principal_congruence_subgroup = new_definition
 `principal_congruence_subgroup n =
        group_kernel (special_linear_group integer_ring:(int^2^2)group,
                      special_linear_group (integer_mod_ring n))
                     (ring_matrix_map (ring_of_int (integer_mod_ring n)))`;;

let IN_CONGRUENCE_SUBGROUP_0_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN congruence_subgroup_0 n <=>
        a * d - b * c = &1 /\ &n divides c`,
  REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT]);;

let IN_CONGRUENCE_SUBGROUP_1_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN congruence_subgroup_1 n <=>
        a * d - b * c = &1 /\ (a == &1) (mod &n) /\ &n divides c /\
        (d == &1) (mod &n)`,
  REWRITE_TAC[congruence_subgroup_1; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT]);;

let IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN principal_congruence_subgroup n <=>
        a * d - b * c = &1 /\ (a == &1) (mod &n) /\ &n divides b /\
        &n divides c /\ (d == &1) (mod &n)`,
  REWRITE_TAC[principal_congruence_subgroup; group_kernel; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
              RING_MAT2_EQ; INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING] THEN
  REWRITE_TAC[INT_REM_EQ; INT_REM_EQ_0] THEN CONV_TAC TAUT);;

let CONGRUENCE_SUBGROUP_0 = prove
 (`!n. congruence_subgroup_0 n subgroup_of special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN CONJ_TAC THENL
   [REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[]; ALL_TAC] THEN
  SIMP_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
    SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUP_1 = prove
 (`!n. congruence_subgroup_1 n subgroup_of special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN CONJ_TAC THENL
   [REWRITE_TAC[congruence_subgroup_1] THEN SET_TAC[]; ALL_TAC] THEN
  SIMP_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2;
    SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INTEGER_RULE);;

let CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!n. principal_congruence_subgroup n SUBSET congruence_subgroup_1 n /\
       congruence_subgroup_1 n SUBSET congruence_subgroup_0 n`,
  ASM_SIMP_TAC[SUBSET; FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
    IN_CONGRUENCE_SUBGROUP_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2]);;

let SL2_S_T = prove
 (`sl2_s IN group_carrier(special_linear_group integer_ring) /\
   sl2_t IN group_carrier(special_linear_group integer_ring)`,
  REWRITE_TAC[sl2_s; sl2_t; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV);;

let RING_MATRIX_TRANSVECTION_MAT2 = prove
 (`(!r c:A. ring_matrix_transvection r 1 2 c:A^2^2 =
            ring_mat2 (ring_1 r) c (ring_0 r) (ring_1 r)) /\
   (!r c:A. ring_matrix_transvection r 2 1 c:A^2^2 =
            ring_mat2 (ring_1 r) (ring_0 r) c (ring_1 r))`,
  SIMP_TAC[ring_matrix_transvection; ring_mat2; CART_EQ; LAMBDA_BETA;
           DIMINDEX_2; FORALL_2; ARITH]);;

let SL2_INTEGER_GENERATED_BY_S_T = prove
 (`group_carrier(subgroup_generated (special_linear_group integer_ring)
                                    {sl2_s,sl2_t}) =
   group_carrier(special_linear_group integer_ring)`,
  ABBREV_TAC
   `h = group_carrier(subgroup_generated (special_linear_group integer_ring)
                                        {sl2_s,sl2_t})` THEN
  SUBGOAL_THEN `(h:int^2^2->bool) subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `sl2_s IN (h:int^2^2->bool) /\ sl2_t IN h` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GENERATED_INC; SL2_S_T];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_mat2 (&1) (&n) (&0) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[GSYM(CONJUNCT1 SPECIAL_LINEAR_GROUP_INTEGER_MAT2)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (&(SUC n)) (&0) (&1):int^2^2 =
      group_mul (special_linear_group integer_ring) sl2_t
                (ring_mat2 (&1) (&n) (&0) (&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[sl2_t; SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_EQ;
                  GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. ring_mat2 (&1) b (&0) (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_INT_CASES] THEN ASM_SMT_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (special_linear_group integer_ring) sl2_s =
    ring_mat2 (&0) (&1) (-- &1) (&0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[sl2_s; SPECIAL_LINEAR_GROUP_INTEGER_MAT2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. ring_mat2 (&1) (&0) c (&1) IN (h:int^2^2->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (&1) (&0) c (&1):int^2^2 =
      group_mul (special_linear_group integer_ring)
       (group_inv (special_linear_group integer_ring) sl2_s)
       (group_mul (special_linear_group integer_ring)
         (ring_mat2 (&1) (--c) (&0) (&1)) sl2_s)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[sl2_s; SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                      RING_MAT2_EQ] THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM INTEGER_SPECIAL_LINEAR_SUBGROUP_GENERATED_BY_TRANSVECTIONS] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; DIMINDEX_2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 /\ j = 2 \/ i = 2 /\ j = 1`
   (DISJ_CASES_THEN(CONJUNCTS_THEN SUBST1_TAC))
  THENL [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_MATRIX_TRANSVECTION_MAT2; INTEGER_RING]);;

let SUBGROUP_GENERATED_SL2_S_T = prove
 (`subgroup_generated (special_linear_group integer_ring) {sl2_s,sl2_t} =
   special_linear_group integer_ring`,
  ASM_SIMP_TAC[GROUPS_EQ; SL2_INTEGER_GENERATED_BY_S_T; SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Reduction mod n maps SL_2(Z) onto SL_2(Z/nZ).                             *)
(* ------------------------------------------------------------------------- *)

let INT_COPRIME_ADD_MUL_EXISTS = prove
 (`!c d n:int.
        ~(c = &0) /\ coprime(c,gcd(d,n)) ==> ?t. coprime(c,d + t * n)`,
  MATCH_MP_TAC INT_PRIME_FACTOR_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN INTEGER_TAC;
    REPEAT STRIP_TAC THEN EXISTS_TAC `&0:int` THEN INTEGER_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `m:int`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:int`; `n:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(p * m:int,gcd(d,n))` THEN INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  ASM_CASES_TAC `(p:int) divides d + t * n` THENL
   [EXISTS_TAC `t + m:int`;
    EXISTS_TAC `t:int` THEN
    ASM_SIMP_TAC[INT_COPRIME_LMUL; INT_PRIME_COPRIME_EQ]] THEN
  REWRITE_TAC[INT_COPRIME_LMUL] THEN CONJ_TAC THENL
   [ALL_TAC; UNDISCH_TAC `coprime(m:int,d + t * n)` THEN INTEGER_TAC] THEN
  SUBGOAL_THEN `coprime(p:int,m) /\ coprime(p,n)` MP_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ] THEN CONJ_TAC THEN DISCH_TAC THENL
     [ASM_MESON_TAC[INT_COPRIME_PRIME];
      ASM_MESON_TAC[INT_COPRIME_PRIME;
        INTEGER_RULE `!p d t n:int. p divides d + t * n /\ p divides n
                                    ==> p divides gcd(d,n)`;
        INTEGER_RULE `!p m:int. p divides p * m`]];
    UNDISCH_TAC `(p:int) divides d + t * n` THEN INTEGER_TAC]);;

let INT_DET2_LIFT = prove
 (`!n a b c d:int.
        (a * d - b * c == &1) (mod n)
        ==> ?a' b' c' d'. (a' == a) (mod n) /\ (b' == b) (mod n) /\
                          (c' == c) (mod n) /\ (d' == d) (mod n) /\
                          a' * d' - b' * c' = &1`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n:int = &0` THENL
   [ASM_SMT_TAC[INT_CONG_MOD_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c':int. ~(c' = &0) /\ (c' == c) (mod n)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `c:int = &0` THENL
     [EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC;
      EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[INT_CONG_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c':int`; `d:int`; `n:int`] INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a * d - b * c:int == &1) (mod n)`; `(c':int == c) (mod n)`] THEN
    INTEGER_TAC;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  SUBGOAL_THEN
   `?a' b':int. (a' == a) (mod n) /\ (b' == b) (mod n) /\
               a' * (d + t * n) - b' * c' = &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a * d - b * c:int == &1) (mod n)`; `(c':int == c) (mod n)`;
      `coprime(c':int,d + t * n)`] THEN
    INTEGER_TAC;
    MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`; `d + t * n:int`] THEN
    ASM_REWRITE_TAC[] THEN INTEGER_TAC]);;

let IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN
        group_carrier(special_linear_group(integer_mod_ring n)) <=>
        a IN ring_carrier(integer_mod_ring n) /\
        b IN ring_carrier(integer_mod_ring n) /\
        c IN ring_carrier(integer_mod_ring n) /\
        d IN ring_carrier(integer_mod_ring n) /\
        (a * d - b * c == &1) (mod &n)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ]);;

let GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. group_epimorphism (special_linear_group integer_ring:(int^2^2)group,
                          special_linear_group (integer_mod_ring n))
                         (ring_matrix_map (ring_of_int (integer_mod_ring n)))`,
  GEN_TAC THEN SIMP_TAC[GROUP_EPIMORPHISM_ALT;
    GROUP_HOMOMORPHISM_RING_MATRIX_MAP_SPECIAL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    SUBSET; group_image; IN_IMAGE; FORALL_RING_MAT2;
    IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DET2_LIFT) THEN
  ASM_SMT_TAC[INT_REM_EQ; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
    RING_MATRIX_MAP_MAT2; INTEGER_MOD_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma_0(n). Gamma_0(n) is the preimage of the upper          *)
(* triangular subgroup of SL_2(Z/nZ), so its index is that of this           *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CONGRUENCE_SUBGROUP_0_PREIMAGE = prove
 (`!n. congruence_subgroup_0 n =
       {x | x IN group_carrier(special_linear_group integer_ring) /\
            ring_matrix_map (ring_of_int (integer_mod_ring n)) x IN
            {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
                 ring_matrix_uppertriangular (integer_mod_ring n) m}}`,
  GEN_TAC THEN REWRITE_TAC[EXTENSION; FORALL_RING_MAT2; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
    RING_MATRIX_MAP_MAT2; RING_MATRIX_UPPERTRIANGULAR_MAT2;
    IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2; INTEGER_MOD_RING_CARRIER_REM;
    INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0; GSYM INT_REM_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  MESON_TAC[]);;

let INDEX_CONGRUENCE_SUBGROUP_0 = prove
 (`!n. group_cosets (special_linear_group integer_ring)
        (congruence_subgroup_0 n) =_c
       group_cosets (special_linear_group(integer_mod_ring n):
                           (int^2^2)group)
        {m | m IN group_carrier(special_linear_group(integer_mod_ring n)) /\
               ring_matrix_uppertriangular (integer_mod_ring n) m}`,
  ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_PREIMAGE; CARD_EQ_GROUP_COSETS_PREIMAGE;
    GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
    UPPER_TRIANGULAR_SUBGROUP_OF_SPECIAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for SL_N: for coprime m and n, reduction    *)
(* mod m and mod n is an isomorphism from SL_N(Z/mnZ) onto the product of    *)
(* SL_N(Z/mZ) and SL_N(Z/nZ), so the order of SL_N(Z/nZ) is multiplicative.  *)
(* ------------------------------------------------------------------------- *)

let INT_REM_EQ_CONG = prove
 (`!a b n:int. a rem n = a /\ (b == a) (mod n) ==> b rem n = a`,
  MESON_TAC[INT_REM_EQ]);;

let GROUP_ISOMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n. coprime(m,n)
         ==> group_isomorphism
              (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
               prod_group (special_linear_group(integer_mod_ring m))
                          (special_linear_group(integer_mod_ring n)))
              (\x. ring_matrix_map (ring_of_int(integer_mod_ring m)) x,
                   ring_matrix_map (ring_of_int(integer_mod_ring n)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring(m * n),integer_mod_ring m)
                     (ring_of_int(integer_mod_ring m)) /\
    ring_homomorphism(integer_mod_ring(m * n),integer_mod_ring n)
                     (ring_of_int(integer_mod_ring n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                INTEGER_MOD_RING_CHAR] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
      special_linear_group(integer_mod_ring m))
     (ring_matrix_map(ring_of_int(integer_mod_ring m))) /\
    group_homomorphism
     (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group,
      special_linear_group(integer_mod_ring n))
     (ring_matrix_map(ring_of_int(integer_mod_ring n)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_MAP_SPECIAL]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                  FORALL_IN_IMAGE] th)) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM_PAIRED; PROD_GROUP;
                  ETA_AX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CROSS; FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`y:int^N^N`; `z:int^N^N`] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:int^N^N` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!u v:int. ?t. (t == u) (mod &m) /\ (t == v) (mod &n)`
    MP_TAC THENL
     [ASM_SMT_TAC[INT_CHINESE_REMAINDER_USUAL; num_coprime];
      REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `crt:int->int->int` THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `(!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
             ==> (y:int^N^N)$i$j rem &m = y$i$j /\
                 (z:int^N^N)$i$j rem &n = z$i$j) /\
      ring_matrix_det (integer_mod_ring m) y = ring_1(integer_mod_ring m) /\
      ring_matrix_det (integer_mod_ring n) z = ring_1(integer_mod_ring n)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(y:int^N^N) IN
         group_carrier(special_linear_group(integer_mod_ring m))`;
        `(z:int^N^N) IN
         group_carrier(special_linear_group(integer_mod_ring n))`] THEN
      ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
        INTEGER_MOD_RING_CARRIER_REM_EQ];
      ALL_TAC] THEN
    ABBREV_TAC
     `x:int^N^N =
      lambda i j. crt ((y:int^N^N)$i$j) ((z:int^N^N)$i$j) rem &(m * n)` THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> (x:int^N^N)$i$j =
                crt ((y:int^N^N)$i$j) ((z:int^N^N)$i$j) rem &(m * n)`
    ASSUME_TAC THENL [EXPAND_TAC "x" THEN SIMP_TAC[LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (ring_of_int(integer_mod_ring m)) (x:int^N^N) = y /\
      ring_matrix_map (ring_of_int(integer_mod_ring n)) (x:int^N^N) = z`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CART_EQ] THEN CONJ_TAC THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; INTEGER_MOD_RING_OF_INT;
                   GSYM INT_OF_NUM_MUL; INT_REM_REM_MUL] THEN
      MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `x:int^N^N` THEN ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM;
      ring_matrix; INTEGER_MOD_RING_CARRIER_REM] THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `integer_mod_ring m`;
                   `ring_of_int(integer_mod_ring m)`; `x:int^N^N`]
                  RING_MATRIX_DET_MAP) THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `integer_mod_ring n`;
                   `ring_of_int(integer_mod_ring n)`; `x:int^N^N`]
                  RING_MATRIX_DET_MAP) THEN
    MP_TAC(ISPECL [`integer_mod_ring(m * n)`; `x:int^N^N`]
                  RING_MATRIX_DET) THEN
    ASM_SIMP_TAC[ring_matrix; INTEGER_MOD_RING_CARRIER_REM] THEN
    SPEC_TAC(`ring_matrix_det (integer_mod_ring(m * n)) (x:int^N^N)`,
             `d:int`) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_CARRIER_REM_EQ;
      INT_REM_EQ] THEN
    X_GEN_TAC `d:int` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b x y:int. coprime(a,b) /\ (y == x) (mod a) /\ (y == x) (mod b)
                    ==> (x == y) (mod (a * b))`) THEN
    ASM_SIMP_TAC[GSYM num_coprime];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; PAIR_EQ;
                INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
    STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:int^N^N. w$i$j`) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:int^N^N. w$i$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; INTEGER_MOD_RING_OF_INT; INT_REM_EQ] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `((x:int^N^N)$i$j == (y:int^N^N)$i$j) (mod (&m * &n))`
    MP_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b x y:int. coprime(a,b) /\ (x == y) (mod a) /\ (x == y) (mod b)
                      ==> (x == y) (mod (a * b))`) THEN
      ASM_REWRITE_TAC[GSYM num_coprime];
      ASM_SIMP_TAC[INT_OF_NUM_MUL; GSYM INT_REM_EQ]]]);;

let ISOMORPHIC_GROUP_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n. coprime(m,n)
         ==> (special_linear_group(integer_mod_ring(m * n)):(int^N^N)group)
             isomorphic_group
             prod_group
              (special_linear_group(integer_mod_ring m):(int^N^N)group)
              (special_linear_group(integer_mod_ring n):(int^N^N)group)`,
  REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[GROUP_ISOMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL = prove
 (`!m n a b.
        coprime(m,n) /\
        group_carrier(special_linear_group(integer_mod_ring m):(int^N^N)group)
        HAS_SIZE a /\
        group_carrier(special_linear_group(integer_mod_ring n):(int^N^N)group)
        HAS_SIZE b
        ==> group_carrier(special_linear_group(integer_mod_ring(m * n)):
                          (int^N^N)group)
            HAS_SIZE (a * b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ o
    MATCH_MP ISOMORPHIC_GROUP_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th]) THEN
  ASM_SIMP_TAC[PROD_GROUP; HAS_SIZE_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The order of SL_2(Z/nZ). A unimodular first row has exactly n completions *)
(* to a matrix of determinant 1, so the order is n times the number of       *)
(* unimodular rows. For n = p^k this gives p^(3k-2) * (p^2 - 1), and then by *)
(* multiplicativity the order is n^3 * prod_(p|n) (1 - 1/p^2) for all n > 0. *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MOD_DET2_LINE = prove
 (`!n a b.
        ~(n = 0) /\ coprime(gcd(a,b),&n)
        ==> {(c,d) | c IN ring_carrier(integer_mod_ring n) /\
                     d IN ring_carrier(integer_mod_ring n) /\
                     (a * d - b * c == &1) (mod &n)}
            HAS_SIZE n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c0 d0:int. (a * d0 - b * c0 == &1) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(gcd(a:int,b),&n)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:int`,`:A`] BIJECTIONS_HAS_SIZE) THEN
  EXISTS_TAC `ring_carrier(integer_mod_ring n)` THEN
  EXISTS_TAC `\t:int. (c0 + t * a) rem &n,(d0 + t * b) rem &n` THEN
  EXISTS_TAC `\p:int#int. (d0 * (FST p - c0) - c0 * (SND p - d0)) rem &n` THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; FORALL_PAIR_THM;
    IN_ELIM_PAIR_THM; INTEGER_MOD_RING_CARRIER_REM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `(a:int * d0 - b * c0 == &1) (mod &n)` THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_REM_EQ_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int * d0 - b * c0 == &1) (mod &n)`;
      `(a:int * d - b * c == &1) (mod &n)`] THEN
    CONV_TAC INTEGER_RULE]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS = prove
 (`!n k. ~(n = 0) /\
         {(a,b) | a IN ring_carrier(integer_mod_ring n) /\
                  b IN ring_carrier(integer_mod_ring n) /\
                  coprime(gcd(a,b),&n)} HAS_SIZE k
         ==> group_carrier(special_linear_group(integer_mod_ring n):
                           (int^2^2)group) HAS_SIZE (k * n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC `\a b. a IN ring_carrier(integer_mod_ring n) /\
                    b IN ring_carrier(integer_mod_ring n) /\
                    coprime(gcd(a,b),&n)` THEN
  EXISTS_TAC `\a b c d. c IN ring_carrier(integer_mod_ring n) /\
                        d IN ring_carrier(integer_mod_ring n) /\
                        (a * d - b * c == &1) (mod &n)` THEN
  ASM_SIMP_TAC[INTEGER_MOD_DET2_LINE; IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:int * d - b * c == &1) (mod &n)` THEN CONV_TAC INTEGER_RULE);;

let HAS_SIZE_INTEGER_MOD_RING_MULTIPLES = prove
 (`!p j. ~(p = 0) /\ ~(j = 0)
         ==> {x | x IN ring_carrier(integer_mod_ring(p * j)) /\ &p divides x}
             HAS_SIZE j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(integer_mod_ring(p * j)) /\ &p divides x} =
    IMAGE (\y. &p * y) (ring_carrier(integer_mod_ring j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE;
      IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ; MULT_EQ_0; GSYM INT_OF_NUM_MUL] THEN
    ASM_SMT_TAC[int_divides; INT_LE_MUL_EQ; INT_LT_LMUL_EQ];
    ASM_SMT_TAC[HAS_SIZE_IMAGE_INJ; HAS_SIZE; FINITE_INTEGER_MOD_RING;
      CARD_INTEGER_MOD_RING; INT_EQ_MUL_LCANCEL]]);;

let HAS_SIZE_UNIMODULAR_ROWS_PRIMEPOW = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> {(a,b) | a IN ring_carrier(integer_mod_ring(p EXP k)) /\
                      b IN ring_carrier(integer_mod_ring(p EXP k)) /\
                      coprime(gcd(a,b),&(p EXP k))}
             HAS_SIZE (p EXP (2 * k) - p EXP (2 * k - 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:int. coprime(gcd(a,b),&(p EXP k)) <=>
              ~(&p divides a /\ &p divides b)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_POW; INT_COPRIME_PRIMEPOW; INT_PRIME;
      INTEGER_RULE `(d:int) divides gcd(a,b) <=> d divides a /\ d divides b`];
    ALL_TAC] THEN
  ABBREV_TAC `s = ring_carrier(integer_mod_ring(p EXP k))` THEN
  SUBGOAL_THEN `(s:int->bool) HAS_SIZE p EXP k /\
                {x | x IN s /\ &p divides x} HAS_SIZE p EXP (k - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[HAS_SIZE; FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
                   EXP_EQ_0; PRIME_IMP_NZ];
      SUBGOAL_THEN `p EXP k = p * p EXP (k - 1)` SUBST1_TAC THENL
       [ASM_SMT_TAC[EXP];
        ASM_SIMP_TAC[HAS_SIZE_INTEGER_MOD_RING_MULTIPLES; EXP_EQ_0; PRIME_IMP_NZ]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(a,b) | a IN s /\ b IN s /\ ~(&p divides a /\ &p divides b)} =
    {(a,b) | a IN s /\ b IN s} DIFF
    {(a,b) | a IN {x | x IN s /\ &p divides x} /\
             b IN {x | x IN s /\ &p divides x}}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p EXP (2 * k) - p EXP (2 * k - 2) =
    p EXP k * p EXP k - p EXP (k - 1) * p EXP (k - 1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[EXP_ADD];
    ASM_SIMP_TAC[HAS_SIZE_DIFF; HAS_SIZE_PRODUCT; SUBSET; FORALL_PAIR_THM;
      IN_ELIM_PAIR_THM; IN_ELIM_THM]]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW = prove
 (`!p k. prime p /\ ~(k = 0)
         ==> group_carrier(special_linear_group(integer_mod_ring(p EXP k)):
                           (int^2^2)group)
             HAS_SIZE p EXP (3 * k - 2) * (p EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `p EXP (3 * k - 2) * (p EXP 2 - 1) =
    (p EXP (2 * k) - p EXP (2 * k - 2)) * p EXP k`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `k:num` num_CASES) THEN
    ASM_REWRITE_TAC[ADD1] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `3 * (j + 1) - 2 = (2 * j + j) + 1 /\ 2 * (j + 1) = 2 * j + 2
      /\ 2 * (j + 1) - 2 = 2 * j`; EXP_ADD; RIGHT_SUB_DISTRIB;
      MULT_CLAUSES; MULT_AC];
    MATCH_MP_TAC HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS THEN
    ASM_SIMP_TAC[HAS_SIZE_UNIMODULAR_ROWS_PRIMEPOW; EXP_EQ_0; PRIME_IMP_NZ]]);;

let MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT = prove
 (`!(f:num->real) e h.
        f 1 = &1 /\
        (!m n. coprime(m,n) /\ ~(m = 0) /\ ~(n = 0)
               ==> f(m * n) = f m * f n) /\
        (!p k. prime p /\ ~(k = 0) ==> f(p EXP k) = &p pow (e * k) * h p)
        ==> !n. ~(n = 0)
                ==> f n = &n pow e * product {p | prime p /\ p divides n} h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. 1 < n ==> f n = &n pow e * product {p | prime p /\ p divides n} h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(a = 0) /\ ~(b = 0)` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`1 < a`; `1 < b`] THEN ARITH_TAC;
        ASM_SIMP_TAC[]] THEN
      SUBGOAL_THEN
       `{p | prime p /\ p divides a * b} =
        {p | prime p /\ p divides a} UNION {p | prime p /\ p divides b}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
        MESON_TAC[PRIME_DIVPROD_EQ];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) PRODUCT_UNION o
        rand o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[FINITE_SPECIAL_DIVISORS; DISJOINT; COPRIME_PRIME];
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_POW_MUL; REAL_MUL_AC]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `{q | prime q /\ q divides p EXP k} = {p}` SUBST1_TAC THENL
       [ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME;
         DIVIDES_REXP];
        REWRITE_TAC[PRODUCT_SING; GSYM REAL_OF_NUM_POW; REAL_POW_POW; MULT_SYM]]];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 1` THENL
     [ASM_REWRITE_TAC[REAL_POW_ONE; DIVIDES_ONE] THEN
      SUBGOAL_THEN `{p | prime p /\ p = 1} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        MESON_TAC[PRIME_1];
        REWRITE_TAC[PRODUCT_CLAUSES] THEN REAL_ARITH_TAC];
      ASM_SMT_TAC[]]]);;

let CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD = prove
 (`!n. ~(n = 0)
       ==> FINITE(group_carrier(special_linear_group(integer_mod_ring n):
                                (int^2^2)group)) /\
           &(CARD(group_carrier(special_linear_group(integer_mod_ring n):
                                (int^2^2)group))) =
           &n pow 3 *
           product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`,
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> FINITE(group_carrier(special_linear_group(integer_mod_ring n):
                                 (int^2^2)group))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier(general_linear_group(integer_mod_ring n):
                    (int^2^2)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP; FINITE_INTEGER_MOD_RING;
      SUBSET; SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
      RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`1`; `1`]
      HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_ROWS) THEN
    ANTS_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `ring_carrier(integer_mod_ring 1) = {&0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTEGER_MOD_RING_CARRIER; IN_SING] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{(a,b) | a IN {&0:int} /\ b IN {&0} /\ coprime(gcd(a,b),&1)} =
        {(&0,&0)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                    PAIR_EQ; INT_COPRIME_1];
        REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]];
      SIMP_TAC[HAS_SIZE; MULT_CLAUSES]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC HAS_SIZE_CARD THEN
    ASM_SIMP_TAC[HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MUL; HAS_SIZE];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL HAS_SIZE_SPECIAL_LINEAR_GROUP_INTEGER_MOD_PRIMEPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
    MP_TAC(SPEC `k:num` num_CASES) THEN
    ASM_REWRITE_TAC[ADD1] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE
     `3 * (j + 1) - 2 = 3 * j + 1 /\ 3 * (j + 1) = 3 * j + 3`] THEN
    SUBGOAL_THEN `1 <= p EXP 2 /\ ~(&p:real = &0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0; PRIME_IMP_NZ;
                   REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUB;
                 GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma_0(n) in SL_2(Z) for n > 0, as a product over the       *)
(* primes p dividing n: n * prod (1 + 1/p). On the way: Euler's phi          *)
(* function counts the units of Z/nZ, and phi(n) = n * prod (1 - 1/p).       *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INTEGER_MOD_RING_UNITS = prove
 (`!n. ~(n = 0) ==> {x | ring_unit(integer_mod_ring n) x} HAS_SIZE phi n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | ring_unit(integer_mod_ring n) x} =
    IMAGE (&) {m | coprime(m,n) /\ m < n}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
      IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SMT_TAC[num_coprime; INT_OF_NUM_OF_INT];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    SIMP_TAC[INT_OF_NUM_EQ; HAS_SIZE; PHI_ALT; PHI_FINITE_LEMMA]]);;

let PHI_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> &(phi n) =
           &n * product {p | prime p /\ p divides n} (\p. &1 - inv(&p))`,
  MP_TAC(ISPECL [`\n. (&(phi n):real)`; `1`; `\p. (&1 - inv(&p)):real`]
                MULTIPLICATIVE_PRIME_DIVISORS_PRODUCT) THEN
  REWRITE_TAC[REAL_POW_1; MULT_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[PHI_1; REAL_OF_NUM_MUL; PHI_MULTIPLICATIVE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PHI_PRIMEPOW] THEN
  MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN REWRITE_TAC[ADD_SUB] THEN
  SUBGOAL_THEN `p EXP j <= p EXP (j + 1) /\ ~(&p:real = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ; EXP_ADD; EXP_1] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = x * 1`] THEN
    ASM_SIMP_TAC[LE_MULT_LCANCEL; LE_1; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
  UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD);;

let INDEX_CONGRUENCE_SUBGROUP_0_PRODUCT = prove
 (`!n. ~(n = 0)
       ==> FINITE (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_0 n)) /\
           &(CARD (group_cosets (special_linear_group integer_ring)
                    (congruence_subgroup_0 n))) =
           &n * product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` INDEX_CONGRUENCE_SUBGROUP_0) THEN
  ABBREV_TAC `G = special_linear_group(integer_mod_ring n):(int^2^2)group` THEN
  ABBREV_TAC
   `B = {m:int^2^2 | m IN group_carrier G /\
                     ring_matrix_uppertriangular (integer_mod_ring n) m}` THEN
  ABBREV_TAC
   `c = CARD (group_cosets (G:(int^2^2)group) B)` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(G:(int^2^2)group)) /\
    &(CARD(group_carrier G)) =
    &n pow 3 * product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[CARD_SPECIAL_LINEAR_GROUP_INTEGER_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:int^2^2->bool) subgroup_of G /\ B HAS_SIZE phi n * n`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B"; "G"] THEN
    ASM_SMT_TAC[UPPER_TRIANGULAR_SUBGROUP_OF_SPECIAL_LINEAR_GROUP; HAS_SIZE_CARD;
      HAS_SIZE_INTEGER_MOD_RING_UNITS; HAS_SIZE_SPECIAL_UPPER_TRIANGULAR_2;
      FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; UNIT_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP CARD_HAS_SIZE_CONG) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_GROUP_COSETS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(int^2^2)group`; `B:int^2^2->bool`]
                (GSYM LAGRANGE_THEOREM_GROUP_COSETS)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_SIZE_CARD) THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_of_num`) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; PHI_PRODUCT] THEN
  SUBGOAL_THEN
   `product {p | prime p /\ p divides n} (\p. &1 - inv(&p pow 2)) =
    product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) *
    product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_SPECIAL_DIVISORS] THEN
    ASM_SMT_TAC[PRODUCT_EQ; REAL_POW_2; REAL_INV_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(product {p | prime p /\ p divides n} (\p. &1 - inv(&p)) = &0) /\
    ~(&n:real = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_SPECIAL_DIVISORS; REAL_OF_NUM_EQ] THEN
    ASM_SMT_TAC[PRIME_GE_2; REAL_INV_EQ_1];
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 - inv(&p))`,
             `q1:real`) THEN
    SPEC_TAC(`product {p | prime p /\ p divides n} (\p. &1 + inv(&p))`,
             `q2:real`) THEN
    SPEC_TAC(`&n:real`,`x:real`) THEN SPEC_TAC(`&c:real`,`y:real`) THEN
    CONV_TAC REAL_RING]);;
