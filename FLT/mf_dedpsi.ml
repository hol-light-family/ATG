(* ========================================================================= *)
(* Dedekind's psi function and the number of primitive HNFs.                 *)
(*                                                                           *)
(*   dedekind_psi n = n prod_(p | n) (p + 1) / prod_(p | n) p;               *)
(*   DEDEKIND_PSI_GAMMA0_INDEX: it is [SL2(Z) : Gamma0(n)] for n /= 0.       *)
(*                                                                           *)
(*   CARD_HNF_PRIM: the primitive HNFs of determinant n correspond to the    *)
(*   cosets Gamma0(n) g through the HNF of diag(n, 1) g                      *)
(*   (DIAG_HNFREP_COSET_EQ, DIAG_HNFREP_SURJ), so there are psi(n) of them   *)
(*   (CARD_HNF_PRIM_DEDEKIND_PSI).                                           *)
(*                                                                           *)
(* Proofs. The real form of GAMMA0_INDEX gives n prod (p + 1) =              *)
(* prod p * [SL2(Z) : Gamma0(n)], so the division in dedekind_psi is         *)
(* exact. Two                                                                *)
(* matrices of determinant n have the same HNF iff they differ by SL2(Z) on  *)
(* the left (HNFREP_EQ_SL2Z); for diag(n, 1) g and diag(n, 1) g' this means  *)
(* that n divides c d' - d c' (DIAG_MUL_SL2Z_EQ), the condition for          *)
(* Gamma0(n) g = Gamma0(n) g' (GAMMA0_COSET_EQ_ROWS). A primitive [a b; 0 d] *)
(* is reached by g = [x y; a w] with w == b (mod d) coprime to a             *)
(* (INT_COPRIME_ADD_MUL_EXISTS of Library/sl2z.ml), x w - a y = 1. Maps with *)
(* the same fibres have images of the same size (CARD_IMAGE_EQ_KERNEL).      *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 28 theorems of this file are kept.  *)

needs "FLT/mf_modpoly.ml";;
let mf_dedpsi_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Dedekind's psi function, psi(n) = n prod_(p | n) (1 + 1/p): it is the     *)
(* index of Gamma0(n) in SL2(Z).                                             *)
(* ------------------------------------------------------------------------- *)

let dedekind_psi = new_definition
 `dedekind_psi n =
    (n * nproduct {p | prime p /\ p divides n} (\p. p + 1)) DIV
    nproduct {p | prime p /\ p divides n} (\p. p)`;;

let DEDEKIND_PSI_GAMMA0_INDEX = prove
 (`!n. ~(n = 0)
  ==> dedekind_psi n =
      CARD (group_cosets modular_group (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dedekind_psi] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_PRIME_FACTORS) THEN
  SUBGOAL_THEN `~(nproduct {p | prime p /\ p divides n} (\p. p) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; IN_ELIM_THM] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n * nproduct {p | prime p /\ p divides n} (\p. p + 1) =
    nproduct {p | prime p /\ p divides n} (\p. p) *
        CARD (group_cosets modular_group (congruence_subgroup_0 n))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL;
      REAL_OF_NUM_NPRODUCT; GAMMA0_INDEX] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `p * n * q = n * (q * p):real`] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; GSYM REAL_OF_NUM_ADD; PRIME_IMP_NZ; REAL_OF_NUM_EQ;
             REAL_FIELD `~(p = &0) ==> (&1 + inv p) * p = p + &1`];
    ASM_SIMP_TAC[DIV_MULT]]);;

(* ------------------------------------------------------------------------- *)
(* More on psi: psi(0) = 0, n <= psi(n), and 0 < psi(n) for n /= 0.          *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_PSI_0 = prove
 (`dedekind_psi 0 = 0`,
  REWRITE_TAC[dedekind_psi; MULT_CLAUSES; DIV_0]);;

let LE_DEDEKIND_PSI = prove
 (`!n. n <= dedekind_psi n`,
  GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[DEDEKIND_PSI_0; LE_REFL] THEN REWRITE_TAC[dedekind_psi] THEN
  SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_DIVISORS];
    ALL_TAC] THEN
  ASM_SMT_TAC[NPRODUCT_EQ_0; PRIME_0; LE_RDIV_EQ; LE_MULT_LCANCEL; NPRODUCT_LE]);;

let DEDEKIND_PSI_POS = prove
 (`!n. ~(n = 0) ==> 0 < dedekind_psi n`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` LE_DEDEKIND_PSI) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cosets of Gamma0(n) and the primitive HNFs: g |-> the HNF of          *)
(* diag(n, 1) g is a bijection from Gamma0(n) \ SL2(Z) onto hnf_prim n.      *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_EQ_KERNEL = prove
 (`!(f:A->B) (h:A->C) s.
        (!x y. x IN s /\ y IN s ==> (f x = f y <=> h x = h y)) /\
        FINITE(IMAGE f s)
        ==> CARD(IMAGE f s) = CARD(IMAGE h s)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_SIMP_TAC[CARD_EQ_IMAGES]);;

let MAT2_PRIMITIVE_DIAG_MUL = prove
 (`!n g. g IN group_carrier modular_group
         ==> mat2_primitive
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2;
    INTEGER_MATRIX_MUL_MAT2; mat2_primitive; RING_MAT2_COMPONENT]
  THEN
  CONV_TAC INTEGER_RULE);;

let HNFREP_EQ_SL2Z = prove
 (`!n X Y. ~(n = 0) /\ ring_matrix_det integer_ring X = &n /\
  ring_matrix_det integer_ring Y = &n
           ==> (hnfrep n X = hnfrep n Y <=>
                ?u. u IN group_carrier modular_group /\
                    X = ring_matrix_mul integer_ring u Y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HNFREP) THEN
  MP_TAC(SPECL [`n:num`; `Y:mat2`] HNFREP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MX = hnfrep n X` THEN ABBREV_TAC `MY = hnfrep n Y` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hY:mat2` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hX:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (hX:mat2) = &1 /\
      ring_matrix_det integer_ring (hY:mat2) = &1` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z; INTEGER_MATRIX_MUL_ASSOC;
      MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_LID];
    ASM_SMT_TAC[HNFREP_UNIQUE; MAT2_MUL_IN_SL2Z; INTEGER_MATRIX_MUL_ASSOC]]);;

let DIAG_MUL_SL2Z_EQ = prove
 (`!n a b c d a' b' c' d'.
        a * d - b * c = &1 /\ a' * d' - b' * c' = &1
        ==> ((?u. u IN group_carrier modular_group /\
                  ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                      (ring_mat2 a b c d) =
                  ring_matrix_mul integer_ring u
                      (ring_matrix_mul integer_ring
                       (ring_mat2 (&n) (&0) (&0) (&1))
                                       (ring_mat2 a' b' c' d'))) <=>
             (&n:int) divides (c * d' - d * c'))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXISTS_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              MAT2_EQ; int_divides] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN
    STRIP_TAC THEN EXISTS_TAC `r:int` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
    MAP_EVERY EXISTS_TAC
     [`(a:int) * d' - b * c'`; `(&n:int) * (b * a' - a * b')`; `t:int`;
      `(d:int) * a' - c * b'`] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING]);;

let DIAG_HNFREP_COSET_EQ = prove
 (`!n g g'.
        ~(n = 0) /\ g IN group_carrier modular_group /\
            g' IN group_carrier modular_group
        ==>
        (hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g) =
             hnfrep n
                 (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                  g') <=>
             right_coset modular_group (congruence_subgroup_0 n) g =
             right_coset modular_group (congruence_subgroup_0 n) g')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring
       (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g) =
           &n /\
    ring_matrix_det integer_ring
        (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g')
            = &n`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HNFREP_EQ_SL2Z; GAMMA0_COSET_EQ_ROWS] THEN
  UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
  UNDISCH_TAC `(g':mat2) IN group_carrier modular_group` THEN
  SPEC_TAC(`g':mat2`,`g':mat2`) THEN SPEC_TAC(`g:mat2`,`g:mat2`) THEN
  ASM_SIMP_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
    DIAG_MUL_SL2Z_EQ]);;

let DIAG_HNFREP_PRIM = prove
 (`!n g. ~(n = 0) /\ g IN group_carrier modular_group
         ==> hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g)
                 IN hnf_prim n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
         [`n:num`; `ring_matrix_mul integer_ring
          (ring_mat2 (&n) (&0) (&0) (&1):mat2) (g:mat2)`] HNFREP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `M =
      hnfrep n
          (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
           g)`
          THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[hnf_prim; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(M:mat2) = ring_matrix_mul integer_ring (mat2_adj h)
                     (ring_matrix_mul integer_ring
                      (ring_matrix_mul integer_ring
                       (ring_mat2 (&n) (&0) (&0) (&1):mat2) g)
                               (ring_matrix_1 integer_ring))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_RID] THEN
    UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_MUL_ASSOC;
             MAT2_MUL_ADJ_LEFT;
             INTEGER_MATRIX_MUL_LID];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGER_MATRIX_1_MAT2; IN_MODULAR_GROUP_MAT2;
    MAT2_PRIMITIVE_MUL_SL2Z; MAT2_ADJ_IN_SL2Z; MAT2_PRIMITIVE_DIAG_MUL]);;

let DIAG_HNFREP_SURJ = prove
 (`!n M. ~(n = 0) /\ M IN hnf_prim n
         ==> ?g. g IN group_carrier modular_group /\
                 hnfrep n
                     (ring_matrix_mul integer_ring
                      (ring_mat2 (&n) (&0) (&0) (&1)) g) = M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `mat2_primitive M` THEN
  UNDISCH_TAC `(M:mat2) = (ring_mat2 (&a) (&b) (&0) (&d):mat2)` THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(MP_TAC o SPEC `gcd(&a:int,gcd(&b,&d))`) THEN
  REWRITE_TAC[INT_DIVIDES_0; INTEGER_RULE
   `gcd(a:int,gcd(b,d)) divides a /\ gcd(a,gcd(b,d)) divides b /\
    gcd(a,gcd(b,d)) divides d`] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (INTEGER_RULE
   `gcd(a:int,g) divides &1 ==> coprime(a,g)`)) THEN
  SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&a:int`; `&b:int`; `&d:int`] INT_COPRIME_ADD_MUL_EXISTS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` (MP_TAC o MATCH_MP (INTEGER_RULE
   `coprime(a:int,w) ==> ?x y. x * w - a * y = &1`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  EXISTS_TAC `(ring_mat2 x y (&a) (&b + t * &d):mat2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_MODULAR_GROUP_MAT2];
    ALL_TAC] THEN
  MATCH_MP_TAC HNFREP_UNIQUE THEN
  EXISTS_TAC `(ring_mat2 (&d * x) (t * &d * x - &1) (&1) t:mat2)` THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; IN_HECKE_MATRICES] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC INT_RING;
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `d:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    SUBGOAL_THEN `(&n:int) = &a * &d` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_MUL]; ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

let CARD_HNF_PRIM = prove
 (`!n. ~(n = 0)
  ==> CARD(hnf_prim n) =
      CARD (group_cosets modular_group (congruence_subgroup_0 n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_cosets; SIMPLE_IMAGE] THEN
  SUBGOAL_THEN
   `hnf_prim n =
    IMAGE
        (\g. hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) g))
             (group_carrier modular_group)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; DIAG_HNFREP_SURJ; DIAG_HNFREP_PRIM];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_HNF_PRIM; CARD_IMAGE_EQ_KERNEL; DIAG_HNFREP_COSET_EQ]);;

let CARD_HNF_PRIM_DEDEKIND_PSI = prove
 (`!n. ~(n = 0) ==> CARD(hnf_prim n) = dedekind_psi n`,
  SIMP_TAC[CARD_HNF_PRIM; DEDEKIND_PSI_GAMMA0_INDEX]);;

the_interface := mf_dedpsi_saved_interface;;
