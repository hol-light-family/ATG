(* ========================================================================= *)
(* Local and global estimates for the height obstruction. One column for     *)
(* each complex embedding of the number field (log Frobenius norm) and one   *)
(* dyadic column (levels of entrywise divisibility by 2, away from odd       *)
(* denominators); the mean tax over the columns; an algebraic integer whose  *)
(* local bounds have negative tax is zero                                    *)
(* (TR_SCHANUEL_TENSOR_HEIGHT_EXIT_ZERO).                                    *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_local_index k       the set of the columns    *)
(*   tr_schanuel_tensor_height_dyadic_bound k a x  the dyadic bound a for x  *)
(*   tr_schanuel_tensor_height_tax k u             the mean tax of u         *)
(*   tr_schanuel_tensor_height_local_bound k X t v a                         *)
(*                          the bound a for the vector v at the column t     *)
(*   tr_schanuel_tensor_height_integral_entries k X v                        *)
(*                          the entries of v on X are integral               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The field is k:A ring, with field k and ring_char k = 0, or with        *)
(*   number_field k, as hypotheses. That x is integral is                    *)
(*   integral_element (integer_ring,k) (ring_of_int k) x.                    *)
(* - The columns have the type (A->complex)option; they form the set         *)
(*   tr_schanuel_tensor_height_local_index k: NONE (the dyadic column) and   *)
(*   SOME g for g IN complex_embeddings k (ANT/complex_embeddings.ml: the    *)
(*   embeddings, EXTENSIONAL off the carrier). Statements about all columns  *)
(*   quantify over t IN tr_schanuel_tensor_height_local_index k; sums over   *)
(*   the embeddings are sums over complex_embeddings k.                      *)
(* - The power of 2 in k with an integer exponent j is                       *)
(*   tr_schanuel_tensor_height_two_zpow k j (ring_pow of 2 for j >= 0, the   *)
(*   ring_inv of such a power for j < 0). The floor of a real a as an        *)
(*   integer is int_of_real(floor a).                                        *)
(* - tr_schanuel_tensor_height_dyadic_bound k a x also states                *)
(*   x IN ring_carrier k.                                                    *)
(* - Vectors are v:B->A on a finite set X:B->bool of any type B; the tensor  *)
(*   product tr_tensor_tmul and the tensor power tr_tensor_tpow              *)
(*   (TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_PROD, _LOCAL_BOUND_POW) use      *)
(*   formats of idx, with ixprod and ixpow. The format with one point is a   *)
(*   singleton {x0} (TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_UNIT).            *)
(* - Real powers of 2 are &2 rpow a.                                         *)
(* - Lemmas that use entries of v in the field state that the entries lie in *)
(*   the carrier.                                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "Library/floor.ml";;
needs "ANT/integral.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Columns and dyadic bounds.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_local_index = new_definition
 `tr_schanuel_tensor_height_local_index (k:A ring) =
    NONE INSERT IMAGE SOME (complex_embeddings k)`;;

let tr_schanuel_tensor_height_two_zpow = new_definition
 `tr_schanuel_tensor_height_two_zpow (k:A ring) (j:int) =
    if &0 <= j then ring_pow k (ring_of_num k 2) (num_of_int j)
    else ring_inv k (ring_pow k (ring_of_num k 2) (num_of_int(--j)))`;;

let tr_schanuel_tensor_height_dyadic_bound = new_definition
 `tr_schanuel_tensor_height_dyadic_bound (k:A ring) a x <=>
    x IN ring_carrier k /\
    ?j:int d. real_of_int j <= a /\ ODD d /\
              integral_element (integer_ring,k) (ring_of_int k)
                (ring_mul k (ring_mul k x (tr_schanuel_tensor_height_two_zpow k j))
                            (ring_of_num k d))`;;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_INT = prove
 (`!(k:A ring) n. integral_element (integer_ring,k) (ring_of_int k) (ring_of_int k n)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_NUM = prove
 (`!(k:A ring) n. integral_element (integer_ring,k) (ring_of_int k) (ring_of_num k n)`,
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES = prove
 (`(!k:A ring. integral_element (integer_ring,k) (ring_of_int k) (ring_0 k)) /\
   (!k:A ring. integral_element (integer_ring,k) (ring_of_int k) (ring_1 k)) /\
   (!(k:A ring) x.
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_neg k x)) /\
   (!(k:A ring) x y.
        integral_element (integer_ring,k) (ring_of_int k) x /\
        integral_element (integer_ring,k) (ring_of_int k) y
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_add k x y)) /\
   (!(k:A ring) x y.
        integral_element (integer_ring,k) (ring_of_int k) x /\
        integral_element (integer_ring,k) (ring_of_int k) y
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_mul k x y)) /\
   (!(k:A ring) x n.
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_pow k x n))`,
  ASM_SMT_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_1; INTEGRAL_ELEMENT_NEG;
              INTEGRAL_ELEMENT_ADD; INTEGRAL_ELEMENT_MUL; INTEGRAL_ELEMENT_POW;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_SUM = prove
 (`!(k:A ring) (s:C->bool) f.
        FINITE s /\
        (!i. i IN s ==> integral_element (integer_ring,k) (ring_of_int k) (f i))
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_sum k s f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_PRODUCT = prove
 (`!(k:A ring) (s:C->bool) f.
        FINITE s /\
        (!i. i IN s ==> integral_element (integer_ring,k) (ring_of_int k) (f i))
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_product k s f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_GROUP = prove
 (`!(k:A ring) j.
        tr_schanuel_tensor_height_two_zpow k j =
        group_zpow (unit_group k) (ring_of_num k 2) j`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_two_zpow; group_zpow; UNIT_GROUP_POW; UNIT_GROUP]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_UNIT = prove
 (`!k:A ring.
        field k /\ ring_char k = 0 ==> ring_unit k (ring_of_num k 2)`,
  ASM_SMT_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_ADD = prove
 (`!(k:A ring) i j.
        field k /\ ring_char k = 0
        ==> tr_schanuel_tensor_height_two_zpow k (i + j) =
            ring_mul k (tr_schanuel_tensor_height_two_zpow k i)
                       (tr_schanuel_tensor_height_two_zpow k j)`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_GROUP; GROUP_ZPOW_ADD; UNIT_GROUP; IN_ELIM_THM;
           TR_SCHANUEL_TENSOR_HEIGHT_TWO_UNIT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_UNIT = prove
 (`!(k:A ring) j.
        field k /\ ring_char k = 0
        ==> ring_unit k (tr_schanuel_tensor_height_two_zpow k j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_GROUP] THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `ring_of_num k 2:A`; `j:int`] GROUP_ZPOW) THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; TR_SCHANUEL_TENSOR_HEIGHT_TWO_UNIT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER = prove
 (`!(k:A ring) j. tr_schanuel_tensor_height_two_zpow k j IN ring_carrier k`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_two_zpow; RING_POW; RING_INV; RING_OF_NUM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NONZERO = prove
 (`!(k:A ring) j.
        field k /\ ring_char k = 0
        ==> ~(tr_schanuel_tensor_height_two_zpow k j = ring_0 k)`,
  MESON_TAC[FIELD_UNIT; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_UNIT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM = prove
 (`!(k:A ring) n.
        tr_schanuel_tensor_height_two_zpow k (&n) = ring_pow k (ring_of_num k 2) n`,
  REWRITE_TAC[tr_schanuel_tensor_height_two_zpow; INT_POS; NUM_OF_INT_OF_NUM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NORM = prove
 (`!(k:A ring) g j.
        field k /\ ring_homomorphism (k,complex_ring) g
        ==> norm(g(tr_schanuel_tensor_height_two_zpow k j)) =
            &2 rpow (real_of_int j)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC) (SPEC `j:int` INT_IMAGE) THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM; RING_HOMOMORPHISM_POW; RING_OF_NUM;
     RING_HOMOMORPHISM_RING_OF_NUM; COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; COMPLEX_NORM_POW;
     COMPLEX_NORM_CX; RPOW_POW];
    ASM_CASES_TAC `n = 0` THENL
     [ASM_SIMP_TAC[INT_NEG_0; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_height_two_zpow; INT_NEG_NEG; NUM_OF_INT_OF_NUM;
      INT_ARITH `&0:int <= -- &n <=> &n:int = &0`; INT_OF_NUM_EQ; FIELD_HOMOMORPHISM_INV;
      RING_POW; RING_OF_NUM; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
      COMPLEX_RING_INV; COMPLEX_RING_POW; COMPLEX_RING_OF_NUM; COMPLEX_NORM_INV;
      COMPLEX_NORM_POW; COMPLEX_NORM_CX; int_neg_th; int_of_num_th; RPOW_NEG; RPOW_POW] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let TR_SCHANUEL_TENSOR_HEIGHT_ODD_BEZOUT = prove
 (`!d n. ODD d ==> ?p q:int. &d * p + &2 pow n * q = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d,2 EXP n)` MP_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_REXP; COPRIME_2]; ALL_TAC] THEN
  REWRITE_TAC[COPRIME_BEZOUT; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN (MP_TAC o MATCH_MP (ARITH_RULE
    `a - b = 1 ==> a = b + 1`))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
  DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&x:int`; `--(&y):int`];
    MAP_EVERY EXISTS_TAC [`--(&y):int`; `&x:int`]] THEN
  ASM_ARITH_TAC);;

let TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT = prove
 (`!a. real_of_int (int_of_real (floor a)) = floor a`,
  MESON_TAC[int_tybij; FLOOR]);;

let TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT_LE = prove
 (`!a j. real_of_int j <= a ==> j <= int_of_real (floor a)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT; REAL_LE_FLOOR;
              INTEGER_REAL_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO = prove
 (`!(k:A ring) a b x.
        tr_schanuel_tensor_height_dyadic_bound k a x /\ a <= b
        ==> tr_schanuel_tensor_height_dyadic_bound k b x`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_dyadic_bound]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ZERO = prove
 (`!(k:A ring) a. tr_schanuel_tensor_height_dyadic_bound k a (ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_dyadic_bound; RING_0] THEN
  MP_TAC(SPEC `--a:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MAP_EVERY EXISTS_TAC [`--(&n):int`; `1`] THEN
  ASM_SMT_TAC[RING_MUL_LZERO;
    TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER; RING_OF_NUM;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT = prove
 (`!(k:A ring) x.
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> tr_schanuel_tensor_height_dyadic_bound k (&0) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_dyadic_bound] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`&0:int`; `1`] THEN
  ASM_SIMP_TAC[int_of_num_th; REAL_LE_REFL; ARITH; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM;
               RING_POW_0; RING_OF_NUM_1; RING_MUL_RID]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_NEG = prove
 (`!(k:A ring) a x.
        tr_schanuel_tensor_height_dyadic_bound k a x
        ==> tr_schanuel_tensor_height_dyadic_bound k a (ring_neg k x)`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_dyadic_bound; RING_NEG; RING_MUL_LNEG; RING_MUL;
    TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER; RING_OF_NUM;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL = prove
 (`!(k:A ring) a b x y.
        field k /\ ring_char k = 0 /\
        tr_schanuel_tensor_height_dyadic_bound k a x /\
        tr_schanuel_tensor_height_dyadic_bound k b y
        ==> tr_schanuel_tensor_height_dyadic_bound k (a + b) (ring_mul k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_dyadic_bound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC)))
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `e:num`
      STRIP_ASSUME_TAC)))))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MAP_EVERY EXISTS_TAC [`i + j:int`; `d * e:num`] THEN
  ASM_REWRITE_TAC[int_add_th; ODD_MULT] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_ADD; RING_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_mul k x y)
       (ring_mul k (tr_schanuel_tensor_height_two_zpow k i)
                   (tr_schanuel_tensor_height_two_zpow k j)))
       (ring_mul k (ring_of_num k d) (ring_of_num k e)) =
    ring_mul k (ring_mul k (ring_mul k x (tr_schanuel_tensor_height_two_zpow k i))
                           (ring_of_num k d))
               (ring_mul k (ring_mul k y (tr_schanuel_tensor_height_two_zpow k j))
                           (ring_of_num k e)):A`
  SUBST1_TAC THENL
   [RING_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_AT_FLOOR = prove
 (`!(k:A ring) a x.
        field k /\ ring_char k = 0 /\
        tr_schanuel_tensor_height_dyadic_bound k a x
        ==> ?d. ODD d /\
                integral_element (integer_ring,k) (ring_of_int k)
                  (ring_mul k
                     (ring_mul k x
                        (tr_schanuel_tensor_height_two_zpow k
                           (int_of_real(floor a))))
                     (ring_of_num k d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_dyadic_bound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:int` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT_LE) THEN
  ABBREV_TAC `m = num_of_int(int_of_real(floor a) - j)` THEN
  SUBGOAL_THEN `int_of_real(floor a) = j + &m` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_ADD;
               TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k x (ring_mul k (tr_schanuel_tensor_height_two_zpow k j)
                                         (ring_pow k (ring_of_num k 2) m)))
               (ring_of_num k d) =
    ring_mul k (ring_mul k (ring_mul k x (tr_schanuel_tensor_height_two_zpow k j))
                           (ring_of_num k d))
               (ring_pow k (ring_of_num k 2) m):A`
  SUBST1_TAC THENL
   [RING_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
                 TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_NUM]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ADD = prove
 (`!(k:A ring) a x y.
        field k /\ ring_char k = 0 /\
        tr_schanuel_tensor_height_dyadic_bound k a x /\
        tr_schanuel_tensor_height_dyadic_bound k a y
        ==> tr_schanuel_tensor_height_dyadic_bound k a (ring_add k x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:real`; `y:A`]
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_AT_FLOOR) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_AT_FLOOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_height_dyadic_bound]) THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_height_dyadic_bound; RING_ADD] THEN
  MAP_EVERY EXISTS_TAC [`int_of_real(floor a)`; `d * e:num`] THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT; FLOOR; ODD_MULT;
                  RING_OF_NUM_MUL] THEN
  ABBREV_TAC `t = tr_schanuel_tensor_height_two_zpow k (int_of_real(floor a)):A` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_add k x y) t)
               (ring_mul k (ring_of_num k d) (ring_of_num k e)) =
    ring_add k (ring_mul k (ring_mul k (ring_mul k x t) (ring_of_num k d))
                           (ring_of_num k e))
               (ring_mul k (ring_mul k (ring_mul k y t) (ring_of_num k e))
                           (ring_of_num k d)):A`
  SUBST1_TAC THENL
   [RING_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
                 TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_NUM]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_SUM = prove
 (`!(k:A ring) a (s:C->bool) f.
        field k /\ ring_char k = 0 /\ FINITE s /\
        (!i. i IN s ==> tr_schanuel_tensor_height_dyadic_bound k a (f i))
        ==> tr_schanuel_tensor_height_dyadic_bound k a (ring_sum k s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ZERO;
    FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ADD]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_INT_FLOOR = prove
 (`!(k:A ring) a x.
        field k /\ ring_char k = 0 /\
        tr_schanuel_tensor_height_dyadic_bound k a x /\
        integral_element (integer_ring,k) (ring_of_int k) x
        ==> integral_element (integer_ring,k) (ring_of_int k)
              (ring_mul k x
                 (tr_schanuel_tensor_height_two_zpow k (int_of_real(floor a))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_AT_FLOOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  ASSUME_TAC(MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER (ASSUME
    `integral_element (integer_ring,k) (ring_of_int k) (x:A)`)) THEN
  ABBREV_TAC `J = int_of_real(floor a)` THEN
  SUBGOAL_THEN `?n p. (J:int) + &n = &p` STRIP_ASSUME_TAC THENL
   [DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `J:int` INT_IMAGE) THENL
     [MAP_EVERY EXISTS_TAC [`0`; `m:num`] THEN INT_ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`m:num`; `0`] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_HEIGHT_ODD_BEZOUT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
  ABBREV_TAC `t = tr_schanuel_tensor_height_two_zpow k J:A` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (integer_ring,k) (ring_of_int k)
      (ring_mul k (ring_mul k x t) (ring_pow k (ring_of_num k 2) n):A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_ADD; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NUM;
     RING_MUL_ASSOC; RING_POW; RING_OF_NUM; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
     TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k x t =
    ring_add k (ring_mul k (ring_mul k (ring_mul k x t) (ring_of_num k d))
                           (ring_of_int k u))
               (ring_mul k (ring_mul k (ring_mul k x t)
                                       (ring_pow k (ring_of_num k 2) n))
                           (ring_of_int k v)):A`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul k (ring_mul k x t)
                 (ring_of_int k (&d * u + &2 pow n * v)):A` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM(CONJUNCT1(CONJUNCT2 RING_OF_INT_CLAUSES)); RING_MUL_RID; RING_MUL];
      REWRITE_TAC[GSYM RING_OF_INT_CLAUSES; RING_OF_INT_OF_NUM] THEN
      RING_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER]];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
                 TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* The mean tax and the exit from zero.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_tax = new_definition
 `tr_schanuel_tensor_height_tax (k:A ring) (u:(A->complex)option->real) =
    sum (complex_embeddings k) (\g. u (SOME g) + u NONE) /
    (&2 * &(CARD (complex_embeddings k)))`;;

let TR_SCHANUEL_TENSOR_HEIGHT_TAX_CONST = prove
 (`!(k:A ring) x.
        number_field k ==> tr_schanuel_tensor_height_tax k (\t. x) = x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_schanuel_tensor_height_tax; SUM_CONST;
    FINITE_COMPLEX_EMBEDDINGS] THEN
  SUBGOAL_THEN `~(&(CARD(complex_embeddings(k:A ring))) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    CONV_TAC REAL_FIELD]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TAX_ADD = prove
 (`!(k:A ring) u v.
        number_field k
        ==> tr_schanuel_tensor_height_tax k (\t. u t + v t) =
            tr_schanuel_tensor_height_tax k u + tr_schanuel_tensor_height_tax k v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_tax; real_div;
    GSYM REAL_ADD_RDISTRIB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[SUM_ADD; FINITE_COMPLEX_EMBEDDINGS; SUM_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TAX_SCALE = prove
 (`!(k:A ring) c u.
        number_field k
        ==> tr_schanuel_tensor_height_tax k (\t. c * u t) =
            c * tr_schanuel_tensor_height_tax k u`,
  REWRITE_TAC[tr_schanuel_tensor_height_tax; real_div; GSYM REAL_ADD_LDISTRIB;
              SUM_LMUL; REAL_MUL_ASSOC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TAX_NEG_IFF = prove
 (`!(k:A ring) u.
        number_field k
        ==> (tr_schanuel_tensor_height_tax k u < &0 <=>
             sum (complex_embeddings k) (\g. u (SOME g) + u NONE) < &0)`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_tax; CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
    COMPLEX_EMBEDDINGS_NONEMPTY; REAL_LT_LDIV_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PROD_LB = prove
 (`!(k:A ring) y.
        number_field k /\
        integral_element (integer_ring,k) (ring_of_int k) y /\ ~(y = ring_0 k)
        ==> &1 <= product (complex_embeddings k) (\g. norm(g y))`,
  ASM_SIMP_TAC[RING_OF_INTEGERS_NORM_PRODUCT_GE_1; RING_OF_INTEGERS_CARRIER; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_TWO_RPOW = prove
 (`!(s:B->bool) f.
        FINITE s ==> product s (\i. &2 rpow f i) = &2 rpow (sum s f)`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; SUM_CLAUSES; RPOW_0; RPOW_ADD; REAL_ARITH `&0 < &2`]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EXIT_ZERO = prove
 (`!(k:A ring) u x.
        number_field k /\
        integral_element (integer_ring,k) (ring_of_int k) x /\
        tr_schanuel_tensor_height_tax k u < &0 /\
        (!g. g IN complex_embeddings k ==> norm(g x) <= &2 rpow (u (SOME g))) /\
        tr_schanuel_tensor_height_dyadic_bound k (u NONE) x
        ==> x = ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = int_of_real(floor(u (NONE:(A->complex)option)))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_mul k x (tr_schanuel_tensor_height_two_zpow k J):A`]
   TR_SCHANUEL_TENSOR_HEIGHT_PROD_LB) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_INT_FLOOR; INTEGRAL_DOMAIN_MUL_EQ_0;
     TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NONZERO;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  TRANS_TAC REAL_LET_TRANS `product (complex_embeddings k)
                (\g:A->complex. &2 rpow (u (SOME g) + u (NONE:(A->complex)option)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; NORM_POS_LE] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g:A->complex`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:A`; `tr_schanuel_tensor_height_two_zpow k J:A`]) THEN
    ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_CARRIER; COMPLEX_RING_CLAUSES] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ZPOW_NORM; RPOW_ADD;
      NORM_POS_LE; TR_SCHANUEL_TENSOR_HEIGHT_FLOOR_INT; FLOOR; REAL_LE_MUL2;
      RPOW_MONO_LE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_TWO_RPOW; FINITE_COMPLEX_EMBEDDINGS; RPOW_0;
      TR_SCHANUEL_TENSOR_HEIGHT_TAX_NEG_IFF; RPOW_MONO_LT]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD = prove
 (`!a b. &2 rpow (a + b) = &2 rpow a * &2 rpow b`,
  SIMP_TAC[RPOW_ADD; REAL_ARITH `&0 < &2`]);;

let TR_SCHANUEL_TENSOR_HEIGHT_TWO_MONO = prove
 (`!a b. a <= b ==> &2 rpow a <= &2 rpow b`,
  SIMP_TAC[RPOW_MONO_LE; REAL_ARITH `&1 <= &2`]);;

(* ------------------------------------------------------------------------- *)
(* Local bounds of vectors.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_local_bound = new_definition
 `tr_schanuel_tensor_height_local_bound (k:A ring) (X:B->bool)
                                         (t:(A->complex)option) (v:B->A) a <=>
    (t = NONE
     ==> !x. x IN X ==> tr_schanuel_tensor_height_dyadic_bound k a (v x)) /\
    (!g. t = SOME g ==> sum X (\x. norm(g(v x)) pow 2) <= (&2 rpow a) pow 2)`;;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES = prove
 (`!(k:A ring) t.
        t IN tr_schanuel_tensor_height_local_index k <=>
        t = NONE \/ ?g. g IN complex_embeddings k /\ t = SOME g`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_local_index; IN_IMAGE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM = prove
 (`!(k:A ring) g.
        g IN complex_embeddings k ==> ring_homomorphism (k,complex_ring) g`,
  SIMP_TAC[complex_embeddings; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SUM_IXPROD = prove
 (`!X Y (H:idx->real).
        FINITE X /\ FINITE Y
        ==> sum (ixprod X Y) H = sum X (\x. sum Y (\y. H (ixpair x y)))`,
  MATCH_ACCEPT_TAC TR_BASIC_SUM_IXPROD);;

let TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_SUM_IXPI = prove
 (`!(J:B->bool) (C:B->idx->bool) (h:B->idx->real).
        FINITE J /\ (!i. i IN J ==> FINITE (C i))
        ==> product J (\i. sum (C i) (h i)) =
            sum (ixpi J C) (\z. product J (\i. h i (ixapp J z i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `J:B->bool`; `C:B->idx->bool`; `h:B->idx->real`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
  ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]);;

let TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_PRODUCT = prove
 (`!(k:A ring) a (s:C->bool) f.
        field k /\ ring_char k = 0 /\ FINITE s /\
        (!i. i IN s ==> tr_schanuel_tensor_height_dyadic_bound k a (f i))
        ==> tr_schanuel_tensor_height_dyadic_bound k (&(CARD s) * a)
              (ring_product k s f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; REAL_MUL_LZERO; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_height_dyadic_bound;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL]);;

let TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP = prove
 (`!(X:idx->bool) n x i.
        x IN ixpow X n /\ i < n ==> ixapp {i | i < n} x i IN X`,
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; ixpow]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_NEG = prove
 (`!(k:A ring) (X:B->bool) t v a.
        t IN tr_schanuel_tensor_height_local_index k /\
        (!x. x IN X ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_bound k X t v a
        ==> tr_schanuel_tensor_height_local_bound k X t (\x. ring_neg k (v x)) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES;
    tr_schanuel_tensor_height_local_bound] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_NEG; SUM_EQ;
    TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM; RING_HOMOMORPHISM_NEG; COMPLEX_RING_CLAUSES;
    NORM_NEG]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO = prove
 (`!(k:A ring) (X:B->bool) t v a b.
        tr_schanuel_tensor_height_local_bound k X t v a /\ a <= b
        ==> tr_schanuel_tensor_height_local_bound k X t v b`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_local_bound;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO; REAL_LE_TRANS; RPOW_POS_LE; REAL_POW_LE2;
    RPOW_MONO_LE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_COMAP = prove
 (`!(k:A ring) (X:B->bool) (Y:C->bool) (e:C->B) t v a.
        BIJ e Y X /\ tr_schanuel_tensor_height_local_bound k X t v a
        ==> tr_schanuel_tensor_height_local_bound k Y t (\y. v (e y)) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_bound; BIJ; INJ; SURJ] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= z ==> x <= z`) THEN
    SUBGOAL_THEN `X = IMAGE (e:C->B) Y` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[SUM_IMAGE; o_DEF]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_ENTRY = prove
 (`!(k:A ring) (X:B->bool) g v a x.
        FINITE X /\ tr_schanuel_tensor_height_local_bound k X (SOME g) v a /\
        x IN X
        ==> norm(g(v x)) <= &2 rpow a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_bound; distinctness "option";
    injectivity "option"; FORALL_UNWIND_THM1] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  SIMP_TAC[RPOW_POS_LE; REAL_ARITH `&0 <= &2`; ARITH] THEN
  ASM_SMT_TAC[SUM_DELETE; SUM_POS_LE; REAL_LE_POW_2]);;

(* Splits the assumption t IN local index into t = NONE, t = SOME g;
   unfolds the local bounds. *)
let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC =
  let ths = [tr_schanuel_tensor_height_local_bound; distinctness "option";
             GSYM(distinctness "option"); injectivity "option"; FORALL_UNWIND_THM1] in
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE ths) THEN REWRITE_TAC ths;;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_PROD = prove
 (`!(k:A ring) X Y t v u a b.
        field k /\ ring_char k = 0 /\ FINITE X /\ FINITE Y /\
        t IN tr_schanuel_tensor_height_local_index k /\
        (!x. x IN X ==> v x IN ring_carrier k) /\
        (!y. y IN Y ==> u y IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_bound k X t v a /\
        tr_schanuel_tensor_height_local_bound k Y t u b
        ==> tr_schanuel_tensor_height_local_bound k (ixprod X Y) t
              (tr_tensor_tmul k v u) (a + b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THENL
   [REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SUM_IXPROD; TR_TENSOR_TMUL_APPLY] THEN
  SUBGOAL_THEN
   `sum X (\x. sum Y (\y. norm ((g:A->complex) (ring_mul k (v x) (u y))) pow 2)) =
    sum X (\x. norm(g((v:idx->A) x)) pow 2) *
    sum Y (\y. norm(g((u:idx->A) y)) pow 2)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_RMUL; SUM_LMUL; RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES;
                COMPLEX_NORM_MUL; REAL_POW_MUL; SUM_EQ];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_POW_MUL; REAL_LE_POW_2; REAL_LE_MUL2;
      SUM_POS_LE]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_ADD = prove
 (`!(k:A ring) (X:B->bool) t v w a.
        field k /\ ring_char k = 0 /\ FINITE X /\
        t IN tr_schanuel_tensor_height_local_index k /\
        (!x. x IN X ==> v x IN ring_carrier k) /\
        (!x. x IN X ==> w x IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_bound k X t v a /\
        tr_schanuel_tensor_height_local_bound k X t w a
        ==> tr_schanuel_tensor_height_local_bound k X t
              (\x. ring_add k (v x) (w x)) (a + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO;
      TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ADD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  TRANS_TAC REAL_LE_TRANS `sum X (\x:B. &2 * (norm((g:A->complex)(v x)) pow 2 +
                                 norm(g(w x)) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADD; COMPLEX_RING_CLAUSES] THEN
    TRANS_TAC REAL_LE_TRANS `(norm((g:A->complex)(v(x:B))) + norm(g(w x))) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE];
      MP_TAC(SPEC `norm((g:A->complex)(v(x:B))) - norm(g(w x))` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC];
    ASM_SIMP_TAC[SUM_LMUL; SUM_ADD; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; RPOW_POW;
      REAL_POW_1] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_UNIT = prove
 (`!(k:A ring) (x0:B) t.
        t IN tr_schanuel_tensor_height_local_index k
        ==> tr_schanuel_tensor_height_local_bound k {x0} t (\x. ring_1 k) (&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
                TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM; SUM_SING; COMPLEX_RING_CLAUSES;
      COMPLEX_NORM_CX; RPOW_0; RING_HOMOMORPHISM_1]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_POW = prove
 (`!(k:A ring) X t v a n.
        field k /\ ring_char k = 0 /\ FINITE X /\
        t IN tr_schanuel_tensor_height_local_index k /\
        (!x. x IN X ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_bound k X t v a
        ==> tr_schanuel_tensor_height_local_bound k (ixpow X n) t
              (tr_tensor_tpow k v n) (&n * a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_TAC THEN REWRITE_TAC[TR_TENSOR_TPOW_APPLY] THENL
   [X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:real`; `{i:num | i < n}`;
                   `\i. (v:idx->A) (ixapp {i:num | i < n} p i)`]
      TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_PRODUCT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM;
                 TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (X:idx->bool) (\x. norm((g:A->complex)((v:idx->A) x)) pow 2) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    TRANS_TAC EQ_TRANS
     `product {i:num | i < n}
        (\i. sum (X:idx->bool) (\x. norm((g:A->complex)((v:idx->A) x)) pow 2))` THEN
    CONJ_TAC THENL
     [ALL_TAC; SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_PRODUCT_SUM_IXPI; FINITE_NUMSEG_LT; GSYM ixpow] THEN
    MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `p:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\i. (v:idx->A) (ixapp {i:num | i < n} p i)`; `{i:num | i < n}`]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT
        (ASSUME `ring_homomorphism (k,complex_ring) (g:A->complex)`))) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP;
      COMPLEX_RING_PRODUCT; NORM_CPRODUCT; PRODUCT_POW; o_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_POW_2; REAL_POW_LE2; SUM_POS_LE; RPOW_POW; RPOW_RPOW]);;

(* ------------------------------------------------------------------------- *)
(* Integral entries.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_integral_entries = new_definition
 `tr_schanuel_tensor_height_integral_entries (k:A ring) (X:B->bool) (v:B->A) <=>
    !x. x IN X ==> integral_element (integer_ring,k) (ring_of_int k) (v x)`;;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_PROD = prove
 (`!(k:A ring) X Y v u.
        tr_schanuel_tensor_height_integral_entries k X v /\
        tr_schanuel_tensor_height_integral_entries k Y u
        ==> tr_schanuel_tensor_height_integral_entries k (ixprod X Y)
              (tr_tensor_tmul k v u)`,
  ASM_SIMP_TAC[tr_schanuel_tensor_height_integral_entries; TR_BASIC_FORALL_IN_IXPROD;
    TR_TENSOR_TMUL_APPLY; TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SOLID_DOT = prove
 (`!(k:A ring) (X:B->bool) v w.
        FINITE X /\
        tr_schanuel_tensor_height_integral_entries k X v /\
        tr_schanuel_tensor_height_integral_entries k X w
        ==> integral_element (integer_ring,k) (ring_of_int k)
              (ring_sum k X (\x. ring_mul k (v x) (w x)))`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_integral_entries;
              TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
              TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_SUM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_CLEAR = prove
 (`!(k:A ring) (X:B->bool) v.
        number_field k /\ FINITE X /\ (!x. x IN X ==> v x IN ring_carrier k)
        ==> ?z. z IN ring_carrier k /\ ~(z = ring_0 k) /\
                tr_schanuel_tensor_height_integral_entries k X
                  (\x. ring_mul k z (v x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!x:B. ?b. x IN X
              ==> integral_element (integer_ring,k) (ring_of_int k) b /\
                  ~(b = ring_0 k) /\
                  integral_element (integer_ring,k) (ring_of_int k)
                    (ring_mul k b ((v:B->A) x))`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(v:B->A) x`] RING_OF_INTEGERS_DENOMINATOR) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `b:B->A` THEN DISCH_TAC THEN
  EXISTS_TAC `ring_product k X (b:B->A)` THEN REWRITE_TAC[RING_PRODUCT] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_height_integral_entries] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o UNDISCH o SPEC `x:B`) THEN
  MP_TAC(ISPECL [`k:A ring`; `b:B->A`; `X:B->bool`; `x:B`] RING_PRODUCT_DELETE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k ((b:B->A) x) (ring_product k (X DELETE x) b)) (v x) =
    ring_mul k (ring_product k (X DELETE x) b) (ring_mul k (b x) (v x))`
  SUBST1_TAC THENL
   [RING_TAC THEN ASM_SIMP_TAC[RING_PRODUCT] THEN ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_PRODUCT; FINITE_DELETE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_POW = prove
 (`!(k:A ring) X v n.
        tr_schanuel_tensor_height_integral_entries k X v
        ==> tr_schanuel_tensor_height_integral_entries k (ixpow X n)
              (tr_tensor_tpow k v n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_integral_entries; TR_TENSOR_TPOW_APPLY;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_PRODUCT; FINITE_NUMSEG_LT;
    TR_SCHANUEL_TENSOR_HEIGHT_IXPOW_APP]);;

let TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_FITS = prove
 (`!(k:A ring) (X:B->bool) v.
        number_field k /\ FINITE X /\
        tr_schanuel_tensor_height_integral_entries k X v
        ==> ?a. !t. t IN tr_schanuel_tensor_height_local_index k
                    ==> tr_schanuel_tensor_height_local_bound k X t v a`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = sum (complex_embeddings k)
                    (\g:A->complex. sum X (\x:B. norm(g(v x)) pow 2))` THEN
  MP_TAC(ISPECL [`&4`; `M:real`] REAL_ARCH_POW) THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `&N:real` THEN
  X_GEN_TAC `t:(A->complex)option` THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_INDEX_CASES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_local_bound;
    GSYM(distinctness "option"); injectivity "option";
    FORALL_UNWIND_THM1] THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO;
      TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT;
      tr_schanuel_tensor_height_integral_entries];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M:real` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_DELETE; FINITE_COMPLEX_EMBEDDINGS; REAL_LE_POW_2; SUM_POS_LE];
    ASM_SMT_TAC[RPOW_POW; REAL_POW_POW]]);;
