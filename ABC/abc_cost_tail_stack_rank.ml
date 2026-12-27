(* ========================================================================= *)
(* Rank control for a stacked tail (the Horizontal rank paragraph of         *)
(* section 12.1). If each discrepancy is a common error of low rank after    *)
(* stacking the labels plus a tiny error of very low rank at each label, the *)
(* stack over all labels of the high-discrepancy tails has low rank          *)
(* (ABC_COST_HAS_SPLIT_RANK_STACK_TAIL): either enough channels use the tiny *)
(* error, or enough use the common error; the 2^n x 2^n split patterns cost  *)
(* the factor exp(2 n).                                                      *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_tail_split.ml, ABC/abc_cost_tail.ml,               *)
(* Tensor/tr_matrix_approx_defs.ml).                                         *)
(* - The field is a ring r:A ring with field r; the labels and the row and   *)
(*   column indices are FINITE index sets labs, Y, X of any types; the two   *)
(*   families of matrices are P Q:I->num->K->L->A with entries in the        *)
(*   carrier on Y x X for i IN labs and j < n; their difference is           *)
(*   entrywise ring_sub. The threshold is rho.                               *)
(* - The stack of the tails is abc_cost_vcat of the tails                    *)
(*   abc_cost_tail r n Y X beta (P i) (Q i), a matrix with rows              *)
(*   labs CROSS cartesian_product {j | j < n} (\j. Y) and columns            *)
(*   cartesian_product {j | j < n} (\j. X); the bound has the factor         *)
(*   &(CARD X) pow n.                                                        *)
(* - The lemmas ABC_COST_STACK_RANK_VCAT_SUM_LEMMA, _SUM_SETS_LEMMA,         *)
(*   _VCAT_LEMMA, _PROD_LEMMA, _VCAT_PROD_LEMMA, _PIECE_LEMMA, _OUTER_LEMMA  *)
(*   are internal; they use Tensor/tr_matrix_approx_tensor.ml.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_tail.ml";;
needs "ABC/abc_cost_tail_split.ml";;
needs "Tensor/tr_matrix_approx_tensor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_STACK_RANK_COND_01_LEMMA = prove
 (`!(r:A ring) p. (if p then ring_1 r else ring_0 r) IN ring_carrier r`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let ABC_COST_STACK_RANK_EQ_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk (a:K->L->A) b.
        (!i j. i IN s /\ j IN t ==> a i j = b i j) /\
        tr_matrix_approx_low_rank r s t rk b
        ==> tr_matrix_approx_low_rank r s t rk a`,
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN SMT_TAC[]);;

let ABC_COST_STACK_RANK_CARRIER_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) rk (a:K->L->A).
        tr_matrix_approx_low_rank r s t rk a
        ==> !i j. i IN s /\ j IN t ==> a i j IN ring_carrier r`,
  REWRITE_TAC[tr_matrix_approx_low_rank] THEN ASM_SMT_TAC[RMATRIX_ENTRY; RMATRIX_MUL]);;

let ABC_COST_STACK_RANK_VCAT_LEMMA = prove
 (`!(r:A ring) (labs:I->bool) (Y:K->bool) (X:L->bool) rk (A:I->K->L->A).
        FINITE labs /\ FINITE X /\
        (!i. i IN labs ==> tr_matrix_approx_low_rank r Y X rk (A i))
        ==> tr_matrix_approx_low_rank r (labs CROSS Y) X
              (&(CARD labs) * rk) (abc_cost_vcat A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
  EXISTS_TAC
   `rmatrix_reindex (\p:I#K. (SND p,FST p)) (\x:L. x) (labs CROSS Y) X
      (rmatrix_mul (r:A ring) (Y CROSS labs) (X CROSS labs) X
         (tr_matrix_approx_factor_block_diagonal r labs Y X A)
         (RESTRICTION (X CROSS labs) (\p. RESTRICTION X
            (\x. if FST p = x then ring_1 r else ring_0 r))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `y:K`; `x:L`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RMATRIX_REINDEX_COMPONENT; IN_CROSS; RMATRIX_MUL_COMPONENT;
      abc_cost_vcat] THEN
    W(fun (asl,w) ->
      let f = rand(rand w) and v = rand(rator(rand w)) in
      MP_TAC(ISPECL [`r:A ring`; f; `{(x:L,i:I)}`; v] RING_SUM_SUPERSET)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_CROSS; FORALL_PAIR_THM; IN_SING; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x':L`; `i':I`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY; RESTRICTION;
                   IN_CROSS] THEN
      ASM_SMT_TAC[RING_MUL_RZERO; ABC_COST_STACK_RANK_CARRIER_LEMMA; RING_MUL_LZERO; RING_0;
        RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SING; TR_MATRIX_APPROX_FACTOR_BLOCK_DIAGONAL_APPLY; RESTRICTION;
      IN_CROSS] THEN
    ASM_SMT_TAC[ABC_COST_STACK_RANK_CARRIER_LEMMA; RING_MUL_RID];
    MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX THEN
    MAP_EVERY EXISTS_TAC [`(Y:K->bool) CROSS (labs:I->bool)`; `X:L->bool`] THEN
    SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MUL_RIGHT THEN
    ASM_SIMP_TAC[FINITE_CROSS; RMATRIX_RESTRICTION; ABC_COST_STACK_RANK_COND_01_LEMMA] THEN
    ASM_SMT_TAC[SUM_CONST; TR_MATRIX_APPROX_LOW_RANK_BLOCK_DIAGONAL]]);;

let ABC_COST_STACK_RANK_PROD_LEMMA = prove
 (`!(r:A ring) n (Y:K->bool) (X:L->bool) (J:num->bool) rho d (A:num->K->L->A).
        FINITE X /\ d <= &0 /\ J SUBSET {j | j < n} /\ rho <= &(CARD J) /\
        (!j y x. j < n /\ y IN Y /\ x IN X ==> A j y x IN ring_carrier r) /\
        (!j. j IN J
             ==> tr_matrix_approx_low_rank r Y X (exp d * &(CARD X)) (A j))
        ==> tr_matrix_approx_low_rank r
              (cartesian_product {j | j < n} (\j. Y))
              (cartesian_product {j | j < n} (\j. X))
              (exp(rho * d) * &(CARD X) pow n)
              (tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y) (\j. X) A)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC
   `product {j:num | j < n}
      (\j. if j IN J then exp d * &(CARD (X:L->bool)) else &(CARD X))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_PI_KRONECKER THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
    EXISTS_TAC `RESTRICTION (Y:K->bool) (\y. RESTRICTION (X:L->bool)
                  (\x. (A:num->K->L->A) j y x))` THEN
    ASM_SIMP_TAC[RESTRICTION; TR_MATRIX_APPROX_LOW_RANK_WIDTH; RMATRIX_RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product {j:num | j < n}
      (\j. if j IN J then exp d * &(CARD (X:L->bool)) else &(CARD X)) =
    product {j | j < n} (\j. if j IN J then exp d else &1) *
    product {j | j < n} (\j. &(CARD X))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM PRODUCT_MUL; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[PRODUCT_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM PRODUCT_RESTRICT_SET] THEN
  SUBGOAL_THEN `{j | j IN {j:num | j < n} /\ j IN J} = J` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FINITE_SUBSET] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS; GSYM REAL_EXP_N;
    REAL_EXP_MONO_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * d <= b * d <=> &0 <= (a - b) * --d`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let ABC_COST_STACK_RANK_VCAT_PROD_LEMMA = prove
 (`!(r:A ring) n (labs:I->bool) (Y:K->bool) (X:L->bool) (J:num->bool) rho d
    (A:I->num->K->L->A).
        FINITE X /\ d <= &0 /\ J SUBSET {j | j < n} /\ rho <= &(CARD J) /\
        (!i j y x. i IN labs /\ j < n /\ y IN Y /\ x IN X
                   ==> A i j y x IN ring_carrier r) /\
        (!j. j IN J
             ==> tr_matrix_approx_low_rank r (labs CROSS Y) X
                   (exp d * &(CARD X)) (abc_cost_vcat (\i. A i j)))
        ==> tr_matrix_approx_low_rank r
              (labs CROSS cartesian_product {j | j < n} (\j. Y))
              (cartesian_product {j | j < n} (\j. X))
              (exp(rho * d) * &(CARD X) pow n)
              (abc_cost_vcat
                 (\i. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y) (\j. X)
                        (A i)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
  EXISTS_TAC
   `rmatrix_reindex
      (\p:I#(num->K). RESTRICTION {j:num | j < n} (\j. (FST p,SND p j)))
      (\x:num->L. x)
      ((labs:I->bool) CROSS cartesian_product {j | j < n} (\j. (Y:K->bool)))
      (cartesian_product {j | j < n} (\j. (X:L->bool)))
      (tr_matrix_approx_pi_kronecker (r:A ring) {j | j < n}
         (\j. labs CROSS Y) (\j. X)
         (\j. abc_cost_vcat (\i. (A:I->num->K->L->A) i j)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; RMATRIX_REINDEX_COMPONENT; abc_cost_vcat;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
      TR_MATRIX_APPROX_PI_KRONECKER_APPLY; RESTRICTION];
    MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX THEN
    MAP_EVERY EXISTS_TAC
     [`cartesian_product {j:num | j < n} (\j. (labs:I->bool) CROSS (Y:K->bool))`;
      `cartesian_product {j:num | j < n} (\j. (X:L->bool))`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_COST_STACK_RANK_PROD_LEMMA THEN
      EXISTS_TAC `J:num->bool` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; abc_cost_vcat] THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CROSS; IN_CARTESIAN_PRODUCT]]]);;

let ABC_COST_STACK_RANK_SUM_SETS_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) n (d:(num->bool)->bool) rk A.
        d SUBSET {J | J SUBSET {j | j < n}} /\ &0 <= rk /\
        (!J. J IN d ==> tr_matrix_approx_low_rank r s t rk (A J))
        ==> tr_matrix_approx_low_rank r s t (&2 pow n * rk)
              (rmatrix_sum r s t d A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < n}`; `n:num`] HAS_SIZE_POWERSET) THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC `sum (d:(num->bool)->bool) (\J. rk)` THEN
  ASM_SMT_TAC[TR_MATRIX_APPROX_LOW_RANK_FINSET_SUM; FINITE_SUBSET; SUM_CONST; REAL_LE_RMUL;
    REAL_OF_NUM_POW; REAL_OF_NUM_LE; CARD_SUBSET]);;

let ABC_COST_STACK_RANK_VCAT_SUM_LEMMA = prove
 (`!(r:A ring) (labs:I->bool) (Y:K->bool) (X:L->bool) (d:P->bool)
    (A:I->P->K->L->A) p x.
        p IN labs CROSS Y /\ x IN X
        ==> abc_cost_vcat (\i. rmatrix_sum r Y X d (A i)) p x =
            rmatrix_sum r (labs CROSS Y) X d
              (\J. abc_cost_vcat (\i. A i J)) p x`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; abc_cost_vcat; RMATRIX_SUM_COMPONENT]);;

let ABC_COST_STACK_RANK_FINITE_CP_LEMMA = prove
 (`!n (s:B->bool).
        FINITE s ==> FINITE(cartesian_product {j:num | j < n} (\j. s))`,
  SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT]);;

let ABC_COST_STACK_RANK_PIECE_LEMMA = prove
 (`!(r:A ring) n (labs:I->bool) (Y:K->bool) (X:L->bool) (J:num->bool)
    rho d d' (Cm:I->num->K->L->A) (Tm:I->num->K->L->A) (K0:num->bool).
        FINITE labs /\ FINITE X /\ d <= &0 /\ d' <= &0 /\
        &(CARD labs) * exp(rho * d') <= exp(rho * d) /\
        J SUBSET {j | j < n} /\ &2 * rho <= &(CARD J) /\
        K0 SUBSET {j | j < n} /\
        (!i j y x. i IN labs /\ j < n /\ y IN Y /\ x IN X
                   ==> Cm i j y x IN ring_carrier r /\
                       Tm i j y x IN ring_carrier r) /\
        (!j. j IN J
             ==> tr_matrix_approx_low_rank r (labs CROSS Y) X
                   (exp d * &(CARD X)) (abc_cost_vcat (\i. Cm i j))) /\
        (!i j. i IN labs /\ j < n
               ==> tr_matrix_approx_low_rank r Y X
                     (exp d' * &(CARD X)) (Tm i j))
        ==> tr_matrix_approx_low_rank r
              (labs CROSS cartesian_product {j | j < n} (\j. Y))
              (cartesian_product {j | j < n} (\j. X))
              (exp(rho * d) * &(CARD X) pow n)
              (abc_cost_vcat
                 (\i. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y)
                        (\j. X) (\j. if j IN K0 then Tm i j else Cm i j)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `rho <= &(CARD (K0:num->bool))` THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
    EXISTS_TAC `&(CARD (labs:I->bool)) *
                (exp(rho * d') * &(CARD (X:L->bool)) pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABC_COST_STACK_RANK_VCAT_LEMMA THEN
      ASM_SIMP_TAC[ABC_COST_STACK_RANK_FINITE_CP_LEMMA] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC ABC_COST_STACK_RANK_PROD_LEMMA THEN
      EXISTS_TAC `K0:num->bool` THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_POW_LE]];
    MATCH_MP_TAC ABC_COST_STACK_RANK_VCAT_PROD_LEMMA THEN
    EXISTS_TAC `(J:num->bool) DIFF K0` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      SUBGOAL_THEN `CARD (J:num->bool) <= CARD (J DIFF K0) + CARD (K0:num->bool)`
      MP_TAC THENL
       [TRANS_TAC LE_TRANS `CARD((J DIFF K0) UNION (K0:num->bool))` THEN
        ASM_SMT_TAC[CARD_UNION_LE; FINITE_DIFF; CARD_SUBSET; FINITE_UNION; FINITE_SUBSET;
          FINITE_NUMSEG_LT];
        REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD] THEN
        ASM_REAL_ARITH_TAC];
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[]]]);;

let ABC_COST_STACK_RANK_OUTER_LEMMA = prove
 (`!(r:A ring) n (labs:I->bool) (Y:K->bool) (X:L->bool) (J:num->bool)
    rho lam kappa B (Dl:I->num->K->L->A) (G:I->num->K->L->A) Delta.
        field r /\ FINITE labs /\ FINITE Y /\ FINITE X /\
        --lam * B <= &0 /\ --kappa * B <= &0 /\
        &(CARD labs) * exp(rho * (--kappa * B)) <= exp(rho * (--lam * B)) /\
        J SUBSET {j | j < n} /\ &2 * rho <= &(CARD J) /\
        (!i j y x. i IN labs /\ j < n /\ y IN Y /\ x IN X
                   ==> Dl i j y x IN ring_carrier r /\
                       G i j y x IN ring_carrier r /\
                       Dl i j y x = Delta i j y x) /\
        abc_cost_has_split r labs Y X n lam kappa B Delta
        ==> tr_matrix_approx_low_rank r
              (labs CROSS cartesian_product {j | j < n} (\j. Y))
              (cartesian_product {j | j < n} (\j. X))
              (&2 pow n * (exp(rho * (--lam * B)) * &(CARD X) pow n))
              (abc_cost_vcat
                 (\i. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y)
                        (\j. X) (\j. if j IN J then Dl i j else G i j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[abc_cost_has_split]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num->I->K->L->A`
    (X_CHOOSE_THEN `E':num->I->K->L->A` (LABEL_TAC "split"))) THEN
  MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
  EXISTS_TAC
   `rmatrix_sum (r:A ring)
      ((labs:I->bool) CROSS cartesian_product {j | j < n} (\j. (Y:K->bool)))
      (cartesian_product {j | j < n} (\j. (X:L->bool)))
      {K0 | K0 SUBSET {j | j < n}}
      (\K0. abc_cost_vcat
         (\i. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y) (\j. X)
                (\j. if j IN K0
                     then RESTRICTION Y (\y. RESTRICTION X (\x.
                            if j IN J then (E':num->I->K->L->A) j i y x
                            else ring_0 r))
                     else RESTRICTION Y (\y. RESTRICTION X (\x.
                            if j IN J then (E:num->I->K->L->A) j i y x
                            else (G:I->num->K->L->A) i j y x)))))` THEN
  CONJ_TAC THENL
   [(REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
   MAP_EVERY X_GEN_TAC [`i:I`; `w:num->K`; `x:num->L`] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[GSYM ABC_COST_STACK_RANK_VCAT_SUM_LEMMA; IN_CROSS; abc_cost_vcat] THEN
   AP_THM_TAC THEN AP_THM_TAC THEN
   W(MP_TAC o PART_MATCH (rand o rand)
       TR_MATRIX_APPROX_PI_KRONECKER_MULTI_ADD_UNIV o rand o snd) THEN
   ANTS_TAC THENL
    [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RMATRIX_RESTRICTION] THEN
     REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
     DISCH_THEN(SUBST1_TAC o SYM)] THEN
   MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
   REWRITE_TAC[IN_ELIM_THM] THEN
   MAP_EVERY X_GEN_TAC [`j:num`; `y:K`; `z:L`] THEN STRIP_TAC THEN
   ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; RESTRICTION] THEN
   COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO] THEN
   MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[]);
    (MATCH_MP_TAC ABC_COST_STACK_RANK_SUM_SETS_LEMMA THEN
   REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_POW_LE; REAL_POS];
     ALL_TAC] THEN
   X_GEN_TAC `K0:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
   MATCH_MP_TAC ABC_COST_STACK_RANK_PIECE_LEMMA THEN
   MAP_EVERY EXISTS_TAC [`J:num->bool`; `--kappa * B`] THEN
   ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
     ASM_SMT_TAC[RING_0];
     (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
   SUBGOAL_THEN `(j:num) < n` ASSUME_TAC THENL
    [ASM_SMT_TAC[];
     ALL_TAC] THEN
   MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
   EXISTS_TAC `abc_cost_vcat ((E:num->I->K->L->A) j)` THEN CONJ_TAC THENL
    [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; abc_cost_vcat; RESTRICTION];
     REMOVE_THEN "split" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[]]);
     (REPEAT GEN_TAC THEN STRIP_TAC THEN
   ASM_CASES_TAC `(j:num) IN J` THEN ASM_REWRITE_TAC[] THENL
    [MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
     EXISTS_TAC `(E':num->I->K->L->A) j i` THEN ASM_SIMP_TAC[RESTRICTION];
     MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
     EXISTS_TAC `rmatrix_0 (r:A ring) (Y:K->bool) (X:L->bool)` THEN
     ASM_SMT_TAC[rmatrix_0; TR_MATRIX_APPROX_LOW_RANK_MONO; TR_MATRIX_APPROX_LOW_RANK_ZERO;
       REAL_LE_MUL; REAL_EXP_POS_LE]])])]);;

let ABC_COST_HAS_SPLIT_RANK_STACK_TAIL = prove
 (`!(r:A ring) (labs:I->bool) (Y:K->bool) (X:L->bool) n beta lam kappa B
    rho (P:I->num->K->L->A) (Q:I->num->K->L->A).
        field r /\ FINITE labs /\ FINITE Y /\ FINITE X /\
        (!i j y x. i IN labs /\ j < n /\ y IN Y /\ x IN X
                   ==> P i j y x IN ring_carrier r /\
                       Q i j y x IN ring_carrier r) /\
        abc_cost_has_split r labs Y X n lam kappa B
          (\i j y x. ring_sub r (P i j y x) (Q i j y x)) /\
        --lam * B <= &0 /\ --kappa * B <= &0 /\ &2 * rho <= beta * &n /\
        &(CARD labs) * exp(rho * (--kappa * B)) <= exp(rho * (--lam * B))
        ==> tr_matrix_approx_low_rank r
              (labs CROSS cartesian_product {j | j < n} (\j. Y))
              (cartesian_product {j | j < n} (\j. X))
              (exp(&2 * &n + rho * (--lam * B)) * &(CARD X) pow n)
              (abc_cost_vcat (\i. abc_cost_tail r n Y X beta (P i) (Q i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_tail] THEN
  MATCH_MP_TAC ABC_COST_STACK_RANK_EQ_LEMMA THEN
  EXISTS_TAC
   `rmatrix_sum (r:A ring)
      ((labs:I->bool) CROSS cartesian_product {j | j < n} (\j. (Y:K->bool)))
      (cartesian_product {j | j < n} (\j. (X:L->bool)))
      {J | J SUBSET {j | j < n} /\ beta * &n < &(CARD J)}
      (\J. abc_cost_vcat
         (\i. tr_matrix_approx_pi_kronecker r {j | j < n} (\j. Y) (\j. X)
                (\j. if j IN J
                     then rmatrix_sub r Y X ((P:I->num->K->L->A) i j)
                            ((Q:I->num->K->L->A) i j)
                     else Q i j)))` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COST_STACK_RANK_VCAT_SUM_LEMMA];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
  EXISTS_TAC `&2 pow n * (&2 pow n * (exp(rho * (--lam * B)) *
                                       &(CARD (X:L->bool)) pow n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_COST_STACK_RANK_SUM_SETS_LEMMA THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_POW_LE; REAL_POS];
      ALL_TAC] THEN
    X_GEN_TAC `J:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC ABC_COST_STACK_RANK_OUTER_LEMMA THEN
    ASM_SMT_TAC[RMATRIX_SUB_COMPONENT; RING_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS; REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  SUBGOAL_THEN `&2 pow n <= exp(&n)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_ARITH `&n = &n * &1`] THEN
    ASM_SMT_TAC[REAL_EXP_N; REAL_POW_LE2; REAL_EXP_LE_X];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * x = x + x`; REAL_EXP_ADD] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_POW_LE]);;
