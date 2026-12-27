(* ========================================================================= *)
(* Two-error bookkeeping with tables. A table of tensors carries row         *)
(* exponents (archimedean bounds for the row sums) and column exponents      *)
(* (divisibility of the entries by powers of 2); both survive tensor powers; *)
(* trimming rows of large archimedean exponent and columns of large          *)
(* divisibility exponent approximates the total modulo a power of 2          *)
(* (TR_TENSOR_ROBUST_TABLE_TRIM); with prices affine in the two exponents    *)
(* this gives a block discount (TR_TENSOR_ROBUST_TABLE_DISCOUNT).            *)
(*                                                                           *)
(*   tr_tensor_robust_div_by z d          z is divisible by 2 to the power d *)
(*                                        (d an integer)                     *)
(*   (B,C)tr_tensor_robust_table          the type of tables                 *)
(*   tr_tensor_robust_table_mk z a d, accessors _table_z, _table_a, _table_d *)
(*   tr_tensor_robust_table_row J Tb i x, _total Ir J Tb x,                  *)
(*   _arch Ir J X Tb, _divisible Ir J X Tb, _power K Tb,                     *)
(*   _price Tb c al be i j, _priced Ir J Tb L c al be                        *)
(*                                                                           *)
(* Encoding (the row set and the table are written Ir and Tb: I and T are    *)
(* HOL constants).                                                           *)
(* - The power of 2 with an integer exponent d is Cx(&2 rpow real_of_int d). *)
(* - A table is an element of the polymorphic type                           *)
(*   (B,C)tr_tensor_robust_table (define_type; data only): rows of type B,   *)
(*   columns of type C; the entries z i j are tensors idx -> complex on a    *)
(*   format X (a finite set of idx, which is not part of the table). The     *)
(*   rows and columns in use are finite sets Ir:B->bool and J:C->bool given  *)
(*   to tr_tensor_robust_table_row, _total, _arch, _divisible and _priced;   *)
(*   _arch and _divisible also take the format X (their quantifiers range    *)
(*   over Ir, J and X).                                                      *)
(* - The power of a table is tr_tensor_robust_table_power K Tb for a finite  *)
(*   set K:D->bool: rows and columns are functions D -> B and D -> C, the    *)
(*   rows and columns of the power being cartesian_product K (\k. Ir) and    *)
(*   cartesian_product K (\k. J); the format is ixpi K (\k. X), with         *)
(*   coordinates ixapp K x k.                                                *)
(* - Sums and products run over finite sets of any type: vsum, cproduct,     *)
(*   sum, isum. The trimmed set of TR_TENSOR_ROBUST_TABLE_TRIM is a subset   *)
(*   of Ir CROSS J.                                                          *)
(* - The plane is real^2 with dist; tr_tensor_robust_table_priced uses       *)
(*   tr_tensor_tp dist.                                                      *)
(* - In TR_TENSOR_ROBUST_TABLE_DISCOUNT the points are those of the format   *)
(*   ixpi H of the wire index format (H a finite nonempty set of any type),  *)
(*   the product over H of the wire tensor is cproduct over H, and the       *)
(*   conclusion is tr_tensor_block_discount W delta p eta_r                  *)
(*   (Tensor/tr_tensor_robust_block_spec.ml).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_robust_block_spec.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Divisibility by powers of 2 with signed exponents.                        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_div_by = new_definition
 `tr_tensor_robust_div_by (z:complex) (d:int) <=>
    ?c:int. z = Cx(&2 rpow real_of_int d) * Cx(real_of_int c)`;;

let TR_TENSOR_ROBUST_DIV_BY_ZERO = prove
 (`!d:int. tr_tensor_robust_div_by (Cx(&0)) d`,
  ASM_SMT_TAC[tr_tensor_robust_div_by; int_of_num_th; COMPLEX_MUL_RZERO]);;

let TR_TENSOR_ROBUST_DIV_BY_ONE = prove
 (`tr_tensor_robust_div_by (Cx(&1)) (&0)`,
  ASM_SMT_TAC[tr_tensor_robust_div_by; int_of_num_th; RPOW_0; COMPLEX_MUL_LID]);;

let TR_TENSOR_ROBUST_DIV_BY_NEG = prove
 (`!z d. tr_tensor_robust_div_by z d ==> tr_tensor_robust_div_by (--z) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_div_by] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST1_TAC) THEN
  EXISTS_TAC `--c:int` THEN REWRITE_TAC[int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let TR_TENSOR_ROBUST_DIV_BY_ADD = prove
 (`!z w d.
        tr_tensor_robust_div_by z d /\ tr_tensor_robust_div_by w d
        ==> tr_tensor_robust_div_by (z + w) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_div_by] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int` SUBST1_TAC)
                             (X_CHOOSE_THEN `c:int` SUBST1_TAC)) THEN
  EXISTS_TAC `b + c:int` THEN REWRITE_TAC[int_add_th; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let TR_TENSOR_ROBUST_DIV_BY_MUL = prove
 (`!z w d e.
        tr_tensor_robust_div_by z d /\ tr_tensor_robust_div_by w e
        ==> tr_tensor_robust_div_by (z * w) (d + e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_div_by] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:int` SUBST1_TAC)
                             (X_CHOOSE_THEN `c:int` SUBST1_TAC)) THEN
  EXISTS_TAC `b * c:int` THEN
  SIMP_TAC[int_add_th; int_mul_th; RPOW_ADD; REAL_ARITH `&0 < &2`; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let TR_TENSOR_ROBUST_DIV_BY_MONO = prove
 (`!z d e. tr_tensor_robust_div_by z d /\ e <= d
           ==> tr_tensor_robust_div_by z e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_div_by] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:int` SUBST1_TAC) ASSUME_TAC) THEN
  MP_TAC(ISPEC `d - e:int` INT_OF_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[INT_SUB_LE] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `d:int = e + &n` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&(2 EXP n) * c:int` THEN
  ASM_SMT_TAC[int_add_th; RPOW_ADD; RPOW_POW; CX_MUL;
    REAL_OF_NUM_POW]);;

let TR_TENSOR_ROBUST_DIV_BY_SUM = prove
 (`!(s:B->bool) f d.
        FINITE s /\ (!i. i IN s ==> tr_tensor_robust_div_by (f i) d)
        ==> tr_tensor_robust_div_by (vsum s f) d`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  ASM_SMT_TAC[FINITE_INDUCT_STRONG; VSUM_CLAUSES; COMPLEX_VEC_0;
    TR_TENSOR_ROBUST_DIV_BY_ZERO; TR_TENSOR_ROBUST_DIV_BY_ADD]);;

let TR_TENSOR_ROBUST_DIV_BY_PROD = prove
 (`!(s:B->bool) f g.
        FINITE s /\ (!i. i IN s ==> tr_tensor_robust_div_by (f i) (g i))
        ==> tr_tensor_robust_div_by (cproduct s f) (isum s g)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; ISUM_CLAUSES; TR_TENSOR_ROBUST_DIV_BY_ONE;
               FORALL_IN_INSERT; TR_TENSOR_ROBUST_DIV_BY_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Tables and their powers.                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_TABLE_INDUCT,TR_TENSOR_ROBUST_TABLE_RECURSION =
  define_type
   "tr_tensor_robust_table =
      tr_tensor_robust_table_mk (B->C->idx->complex) (B->real) (C->int)";;

let tr_tensor_robust_table_z = define
 `tr_tensor_robust_table_z
    (tr_tensor_robust_table_mk (z:B->C->idx->complex) (a:B->real) (d:C->int)) =
    z`;;

let tr_tensor_robust_table_a = define
 `tr_tensor_robust_table_a
    (tr_tensor_robust_table_mk (z:B->C->idx->complex) (a:B->real) (d:C->int)) =
    a`;;

let tr_tensor_robust_table_d = define
 `tr_tensor_robust_table_d
    (tr_tensor_robust_table_mk (z:B->C->idx->complex) (a:B->real) (d:C->int)) =
    d`;;

let tr_tensor_robust_table_row = new_definition
 `tr_tensor_robust_table_row (J:C->bool) (Tb:(B,C)tr_tensor_robust_table)
                             (i:B) (x:idx) =
    vsum J (\j. tr_tensor_robust_table_z Tb i j x)`;;

let tr_tensor_robust_table_total = new_definition
 `tr_tensor_robust_table_total (Ir:B->bool) (J:C->bool)
                               (Tb:(B,C)tr_tensor_robust_table) (x:idx) =
    vsum Ir (\i. tr_tensor_robust_table_row J Tb i x)`;;

let tr_tensor_robust_table_arch = new_definition
 `tr_tensor_robust_table_arch (Ir:B->bool) (J:C->bool) (X:idx->bool)
                              (Tb:(B,C)tr_tensor_robust_table) <=>
    !i x. i IN Ir /\ x IN X
          ==> norm(tr_tensor_robust_table_row J Tb i x) <=
              &2 rpow (--(tr_tensor_robust_table_a Tb i))`;;

let tr_tensor_robust_table_divisible = new_definition
 `tr_tensor_robust_table_divisible (Ir:B->bool) (J:C->bool) (X:idx->bool)
                                   (Tb:(B,C)tr_tensor_robust_table) <=>
    !i j x. i IN Ir /\ j IN J /\ x IN X
            ==> tr_tensor_robust_div_by (tr_tensor_robust_table_z Tb i j x)
                  (tr_tensor_robust_table_d Tb j)`;;

let tr_tensor_robust_table_power = new_definition
 `tr_tensor_robust_table_power (K:D->bool) (Tb:(B,C)tr_tensor_robust_table) =
    tr_tensor_robust_table_mk
      (\i j x. cproduct K (\k. tr_tensor_robust_table_z Tb (i k) (j k)
                                 (ixapp K x k)))
      (\i. sum K (\k. tr_tensor_robust_table_a Tb (i k)))
      (\j. isum K (\k. tr_tensor_robust_table_d Tb (j k)))`;;

let TR_TENSOR_ROBUST_TABLE_DIVISIBLE_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb (K:D->bool).
        FINITE K /\ tr_tensor_robust_table_divisible Ir J X Tb
        ==> tr_tensor_robust_table_divisible
              (cartesian_product K (\k. Ir)) (cartesian_product K (\k. J))
              (ixpi K (\k. X)) (tr_tensor_robust_table_power K Tb)`,
  ASM_SIMP_TAC[tr_tensor_robust_table_divisible; tr_tensor_robust_table_power;
               tr_tensor_robust_table_z; tr_tensor_robust_table_d;
               IN_CARTESIAN_PRODUCT; TR_TENSOR_ROBUST_DIV_BY_PROD;
               TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_TABLE_POWER_ROW = prove
 (`!(J:C->bool) (Tb:(B,C)tr_tensor_robust_table) (K:D->bool) i x.
        FINITE K /\ FINITE J
        ==> tr_tensor_robust_table_row (cartesian_product K (\k. J))
              (tr_tensor_robust_table_power K Tb) i x =
            cproduct K (\k. tr_tensor_robust_table_row J Tb (i k)
                              (ixapp K x k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_robust_table_row; tr_tensor_robust_table_power;
              tr_tensor_robust_table_z] THEN
  MP_TAC(ISPECL [`complex_ring`; `K:D->bool`; `\k:D. (J:C->bool)`;
                 `\(k:D) (j:C). tr_tensor_robust_table_z
                                  (Tb:(B,C)tr_tensor_robust_table)
                                  ((i:D->B) k) j (ixapp K x k)`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM; COMPLEX_RING_PRODUCT;
               FINITE_CARTESIAN_PRODUCT_FINITE]);;

let TR_TENSOR_ROBUST_TABLE_POWER_TOTAL = prove
 (`!(Ir:B->bool) (J:C->bool) Tb (K:D->bool) x.
        FINITE K /\ FINITE Ir /\ FINITE J
        ==> tr_tensor_robust_table_total (cartesian_product K (\k. Ir))
              (cartesian_product K (\k. J)) (tr_tensor_robust_table_power K Tb) x =
            cproduct K (\k. tr_tensor_robust_table_total Ir J Tb (ixapp K x k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_robust_table_total] THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_POWER_ROW] THEN
  MP_TAC(ISPECL [`complex_ring`; `K:D->bool`; `\k:D. (Ir:B->bool)`;
                 `\(k:D) (i:B). tr_tensor_robust_table_row (J:C->bool)
                                  (Tb:(B,C)tr_tensor_robust_table)
                                  i (ixapp K x k)`]
    TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA) THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUM; COMPLEX_RING_PRODUCT;
               FINITE_CARTESIAN_PRODUCT_FINITE]);;

let TR_TENSOR_ROBUST_TABLE_RPOW_SUM_LEMMA = prove
 (`!(s:A->bool) y. FINITE s ==> &2 rpow (sum s y) = product s (\i. &2 rpow (y i))`,
  MATCH_ACCEPT_TAC TR_TENSOR_PRICE_SUMS_RPOW_SUM_LEMMA);;

let TR_TENSOR_ROBUST_TABLE_ARCH_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb (K:D->bool).
        FINITE K /\ FINITE J /\ tr_tensor_robust_table_arch Ir J X Tb
        ==> tr_tensor_robust_table_arch
              (cartesian_product K (\k. Ir)) (cartesian_product K (\k. J))
              (ixpi K (\k. X)) (tr_tensor_robust_table_power K Tb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_table_arch; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_POWER_ROW; NORM_CPRODUCT] THEN
  ASM_SMT_TAC[tr_tensor_robust_table_power; tr_tensor_robust_table_a; SUM_NEG;
              TR_TENSOR_ROBUST_TABLE_RPOW_SUM_LEMMA; PRODUCT_LE; NORM_POS_LE;
              TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_TABLE_TRIM = prove
 (`!(Ir:B->bool) (J:C->bool) X Tb p b.
        FINITE Ir /\ FINITE J /\
        tr_tensor_robust_table_arch Ir J X Tb /\
        tr_tensor_robust_table_divisible Ir J X Tb /\
        &(CARD Ir) <= &2 rpow b
        ==> ?s. s SUBSET (Ir CROSS J) /\
                (!t. t IN s
                     ==> tr_tensor_robust_table_a Tb (FST t) <= &p + b /\
                         tr_tensor_robust_table_d Tb (SND t) <= &p) /\
                (!x. x IN X
                     ==> ?c:int.
                           norm(tr_tensor_robust_table_total Ir J Tb x -
                                vsum s (\t. tr_tensor_robust_table_z Tb
                                              (FST t) (SND t) x) -
                                Cx(&2) pow p * Cx(real_of_int c))
                           <= inv(&2 pow p))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `{i:B | i IN Ir /\ tr_tensor_robust_table_a Tb i <= &p + b} CROSS
              {j:C | j IN J /\ tr_tensor_robust_table_d Tb j <= &p}` THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
   `FINITE {i:B | i IN Ir /\
                 tr_tensor_robust_table_a (Tb:(B,C)tr_tensor_robust_table) i
                 <= &p + b} /\
    {i:B | i IN Ir /\ tr_tensor_robust_table_a Tb i <= &p + b} SUBSET Ir /\
    FINITE {j:C | j IN J /\ tr_tensor_robust_table_d Tb j <= &p} /\
    {j:C | j IN J /\ tr_tensor_robust_table_d Tb j <= &p} SUBSET J`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`R = {i:B | i IN Ir /\
               tr_tensor_robust_table_a (Tb:(B,C)tr_tensor_robust_table) i
               <= &p + b}`;
    `Cc = {j:C | j IN J /\
                tr_tensor_robust_table_d (Tb:(B,C)tr_tensor_robust_table) j
                <= &p}`]) THEN
  (SUBGOAL_THEN
   `tr_tensor_robust_div_by
      (vsum (R:B->bool) (\i. vsum ((J:C->bool) DIFF Cc)
         (\j. tr_tensor_robust_table_z (Tb:(B,C)tr_tensor_robust_table) i j x)))
      (&p)`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_DIV_BY_SUM; FINITE_DIFF; TR_TENSOR_ROBUST_DIV_BY_MONO;
     tr_tensor_robust_table_divisible];
    ALL_TAC]) THEN
  (REWRITE_TAC[tr_tensor_robust_div_by] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:int` THEN REWRITE_TAC[int_of_num_th; RPOW_POW; CX_POW] THEN
  DISCH_TAC) THEN
  (SUBGOAL_THEN
   `tr_tensor_robust_table_total (Ir:B->bool) (J:C->bool)
      (Tb:(B,C)tr_tensor_robust_table) x -
    vsum ((R:B->bool) CROSS (Cc:C->bool))
      (\t. tr_tensor_robust_table_z Tb (FST t) (SND t) x) -
    Cx(&2) pow p * Cx(real_of_int c) =
    vsum (Ir DIFF R) (\i. tr_tensor_robust_table_row J Tb i x)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[tr_tensor_robust_table_total; tr_tensor_robust_table_row;
                 VSUM_CROSS; VSUM_DIFF; VSUM_SUB] THEN
    MATCH_MP_TAC(VECTOR_ARITH `b:real^2 = b' ==> a - b - (c - b') = a - c`) THEN
    REFL_TAC;
    ALL_TAC]) THEN
  (TRANS_TAC REAL_LE_TRANS `&(CARD ((Ir:B->bool) DIFF R)) * &2 rpow (--(&p + b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
    X_GEN_TAC `i:B` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&2 rpow (--(tr_tensor_robust_table_a
      (Tb:(B,C)tr_tensor_robust_table) i))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_robust_table_arch];
      MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_ARITH `&1 <= &2`] THEN
      UNDISCH_TAC `~((i:B) IN R)` THEN EXPAND_TAC "R" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC]) THEN
  (TRANS_TAC REAL_LE_TRANS `&2 rpow b * &2 rpow (--(&p + b))` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; RPOW_POS_LE; CARD_SUBSET;
      SUBSET_DIFF];
    ASM_SMT_TAC[RPOW_ADD; RPOW_NEG; RPOW_POW]]));;

(* ------------------------------------------------------------------------- *)
(* Affine prices and the block discount.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_table_price = new_definition
 `tr_tensor_robust_table_price (Tb:(B,C)tr_tensor_robust_table) c al be
                               (i:B) (j:C) =
    c + al * tr_tensor_robust_table_a Tb i +
    be * real_of_int (tr_tensor_robust_table_d Tb j)`;;

let TR_TENSOR_ROBUST_TABLE_PRICE_SUM = prove
 (`!(Tb:(B,C)tr_tensor_robust_table) c al be (K:D->bool) i j.
        FINITE K
        ==> sum K (\k. tr_tensor_robust_table_price Tb c al be (i k) (j k)) =
            tr_tensor_robust_table_price (tr_tensor_robust_table_power K Tb)
              (&(CARD K) * c) al be i j`,
  ASM_SIMP_TAC[tr_tensor_robust_table_price; tr_tensor_robust_table_power;
    tr_tensor_robust_table_a; tr_tensor_robust_table_d; int_isum; SUM_ADD; SUM_LMUL;
    SUM_CONST]);;

let tr_tensor_robust_table_priced = new_definition
 `tr_tensor_robust_table_priced (Ir:B->bool) (J:C->bool)
     (Tb:(B,C)tr_tensor_robust_table) (L:(real^2)layout) c al be <=>
    !i j. i IN Ir /\ j IN J
          ==> tr_tensor_tp dist L (tr_tensor_robust_table_z Tb i j)
                (tr_tensor_robust_table_price Tb c al be i j)`;;

let TR_TENSOR_ROBUST_TABLE_CARD_ROWS_POWER = prove
 (`!(Ir:B->bool) (J:C->bool) r n.
        FINITE Ir /\ FINITE J /\ ~(J = {}) /\
        &(CARD (Ir CROSS J)) <= &2 rpow r
        ==> &(CARD (cartesian_product {k | k < n} (\k. Ir))) <=
            &2 rpow (r * &n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{k:num | k < n}`; `\k:num. (Ir:B->bool)`]
    TR_BASIC_CARD_CARTESIAN_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; NPRODUCT_CONST; CARD_NUMSEG_LT] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SIMP_TAC[GSYM REAL_OF_NUM_POW; GSYM RPOW_RPOW; REAL_ARITH `&0 <= &2`; RPOW_POW] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD((Ir:B->bool) CROSS (J:C->bool)))` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; CARD_CROSS] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; CARD_EQ_0]);;

let TR_TENSOR_ROBUST_TABLE_DISCOUNT = prove
 (`!(Ir:B->bool) (J:C->bool) (H:D->bool) (W:(real^2)wires) delta eta_r c al be p
    (Tb:(B,C)tr_tensor_robust_table).
        FINITE Ir /\ ~(Ir = {}) /\ FINITE J /\ ~(J = {}) /\
        FINITE H /\ ~(H = {}) /\
        (!x. x IN ixpi H (\h. tr_tensor_wires_index W)
             ==> tr_tensor_robust_table_total Ir J Tb x =
                 cproduct H (\h. tr_tensor_wires_tensor complex_ring W
                                   (ixapp H x h))) /\
        tr_tensor_robust_table_arch Ir J (ixpi H (\h. tr_tensor_wires_index W)) Tb /\
        tr_tensor_robust_table_divisible Ir J
          (ixpi H (\h. tr_tensor_wires_index W)) Tb /\
        tr_tensor_robust_table_priced Ir J Tb
          (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W)) c al be /\
        &(CARD (Ir CROSS J)) <= &2 rpow (eta_r * &(CARD H)) /\
        &0 <= al /\ &0 <= be /\
        c + (al * (&p + eta_r) + be * &p) * &(CARD H) <=
        (tr_tensor_wires_cost dist W - delta) * &(CARD H)
        ==> tr_tensor_block_discount W delta p eta_r`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:D`,`:B`; `:B#C`,`:C`]
    TR_TENSOR_BLOCK_DISCOUNT_INTRO) THEN
  MAP_EVERY EXISTS_TAC
   [`H:D->bool`; `(Ir:B->bool) CROSS (J:C->bool)`;
    `\t:B#C. tr_tensor_robust_table_z (Tb:(B,C)tr_tensor_robust_table)
               (FST t) (SND t)`;
    `\t:B#C. tr_tensor_robust_table_price (Tb:(B,C)tr_tensor_robust_table)
               c al be (FST t) (SND t)`] THEN
  ASM_SIMP_TAC[FINITE_CROSS; CROSS_EQ_EMPTY] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CROSS; tr_tensor_robust_table_priced]; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  ABBREV_TAC `K = {i:num | i < k}` THEN
  SUBGOAL_THEN `FINITE (K:num->bool) /\ CARD K = k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`cartesian_product (K:num->bool) (\i. Ir:B->bool)`;
    `cartesian_product (K:num->bool) (\i. J:C->bool)`;
    `ixpi (K:num->bool) (\i. ixpi (H:D->bool)
                               (\h. tr_tensor_wires_index (W:(real^2)wires)))`;
    `tr_tensor_robust_table_power (K:num->bool) (Tb:(B,C)tr_tensor_robust_table)`;
    `p * k * CARD(H:D->bool)`; `eta_r * &(CARD(H:D->bool)) * &k`]
   TR_TENSOR_ROBUST_TABLE_TRIM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; TR_TENSOR_ROBUST_TABLE_ARCH_POWER;
                 TR_TENSOR_ROBUST_TABLE_DIVISIBLE_POWER] THEN
    MP_TAC(ISPECL [`Ir:B->bool`; `J:C->bool`; `eta_r * &(CARD(H:D->bool))`; `k:num`]
      TR_TENSOR_ROBUST_TABLE_CARD_ROWS_POWER) THEN
    ASM_REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `s:((num->B)#(num->C))->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bd") (LABEL_TAC "apx")))) THEN
  SUBGOAL_THEN `FINITE (s:((num->B)#(num->C))->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_CROSS; FINITE_CARTESIAN_PRODUCT_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN (s:((num->B)#(num->C))->bool)
        ==> FST t IN cartesian_product (K:num->bool) (\i. Ir:B->bool) /\
            SND t IN cartesian_product K (\i. J:C->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_CROSS]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\t:(num->B)#(num->C).
                       RESTRICTION (K:num->bool) (\i. (FST t i, SND t i))) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED; IN_CROSS;
      IN_CARTESIAN_PRODUCT];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `t:(num->B)#(num->C)` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_PRICE_SUM] THEN REWRITE_TAC[ETA_AX] THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `t:(num->B)#(num->C)`) THEN
    REWRITE_TAC[tr_tensor_robust_table_price] THEN
    ABBREV_TAC `A = tr_tensor_robust_table_a
                      (tr_tensor_robust_table_power (K:num->bool)
                         (Tb:(B,C)tr_tensor_robust_table))
                      (FST (t:(num->B)#(num->C)))` THEN
    ABBREV_TAC `Dd = tr_tensor_robust_table_d
                       (tr_tensor_robust_table_power (K:num->bool)
                          (Tb:(B,C)tr_tensor_robust_table))
                       (SND (t:(num->B)#(num->C)))` THEN
    REWRITE_TAC[int_le; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `al * A <= al * (&p * &k * &(CARD(H:D->bool)) + eta_r * &(CARD H) * &k) /\
      be * real_of_int Dd <= be * (&p * &k * &(CARD H)) /\
      (c + (al * (&p + eta_r) + be * &p) * &(CARD H)) * &k <=
      ((tr_tensor_wires_cost dist (W:(real^2)wires) - delta) * &(CARD H)) * &k`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL];
      CONV_TAC REAL_ARITH];
    ALL_TAC]) THEN
  (X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x IN ixpi (K:num->bool)
           (\i. ixpi (H:D->bool) (\h. tr_tensor_wires_index (W:(real^2)wires)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ixpow];
    ALL_TAC] THEN
  REMOVE_THEN "apx" (MP_TAC o SPEC `x:idx`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:int` THEN
  MATCH_MP_TAC(MESON[] `a = b ==> a <= e ==> b <= e`) THEN AP_TERM_TAC THEN
  BINOP_TAC THEN REWRITE_TAC[] THEN BINOP_TAC) THENL
  [ASM_SIMP_TAC[TR_TENSOR_ROBUST_TABLE_POWER_TOTAL; TR_TENSOR_TENSORS_COMPLEX;
                TR_BASIC_IXAPP_IN_IXPI];
   (CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a1:num->B`; `b1:num->C`; `a2:num->B`; `b2:num->C`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `(a1:num->B),(b1:num->C)` th) THEN
      MP_TAC(SPEC `(a2:num->B),(b2:num->C)` th)) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `K:num->bool` THEN
    ASM_SMT_TAC[IN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:(num->B)#(num->C)` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM; TR_TENSOR_TENSORS_COMPLEX; tr_tensor_robust_table_power;
    tr_tensor_robust_table_z] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[RESTRICTION_DEFINED])]);;
