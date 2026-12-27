(* ========================================================================= *)
(* Bounds after extraction: scaling, differentiating and the general         *)
(* abc_vanishing_extract respect the degree bound                            *)
(* (ABC_VANISHING_DEG_EXTRACT, ABC_VANISHING_DEG_AFFINE), with controlled    *)
(* losses in the two directional vanishing conditions                        *)
(* (ABC_VANISHING_LOW_EXTRACT, ABC_VANISHING_LOW_POW_X_EXTRACT, together     *)
(* ABC_VANISHING_LOSS_EXTRACT); the stability lemma                          *)
(* (ABC_VANISHING_STABILITY) does the work on the power condition. The       *)
(* losses are budgeted by abc_vanishing_with_loss: zero loss at the start    *)
(* from abc_count_strong (ABC_VANISHING_START_LOSS),                         *)
(* abc_vanishing_dir_good at the end if the loss fits                        *)
(* (ABC_VANISHING_END_LOSS), no loss for a slice                             *)
(* (ABC_VANISHING_LOSS_SLICE) and the weight of n for a scaled derivative    *)
(* after an invertible linear change                                         *)
(* (ABC_VANISHING_LOSS_PULL_SCALED_DIFF).                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_vanishing_extract.ml (with its type variables S    *)
(*   and I) and ABC/abc_vanishing_statement.ml. The budget is                *)
(*   abc_vanishing_with_loss p s r eps D L f; in the power condition for e   *)
(*   the loss is &e * &s * L.                                                *)
(* - The hypotheses: characteristic p is ring_char r = p, with ~(s = 0);     *)
(*   the invertibility of c (there is d with c d = 1) is stated with         *)
(*   rmatrix_mul and rmatrix_1 over the index set of the j < 2; the          *)
(*   multi-index n of ABC_VANISHING_LOSS_PULL_SCALED_DIFF has finite         *)
(*   support.                                                                *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2).       *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_vanishing_statement.ml";;
needs "ABC/abc_vanishing_extract.ml";;
needs "ABC/abc_vanishing_stability.ml";;
needs "ABC/abc_witt_bounds.ml";;
needs "ABC/abc_witt_weights_coeff_l.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Degree.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_VANISHING_DEG_ZERO_WEIGHT = prove
 (`!(r:A ring) (f:(V->num)->A). abc_witt_deg r (\i. &0) (&0) f`,
  REWRITE_TAC[abc_witt_deg; abc_witt_on_supp; ABC_WITT_WEIGHT_ZERO;
              REAL_LE_REFL]);;

let ABC_VANISHING_W_DEG_LEFT = prove
 (`!p s (r:A ring) (v:W->real) (x:num->(V->num)->A).
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V)))
        ==> abc_witt_w_deg p s r (tr_sum_elim (\i:V. &0) v) (&0)
              (tr_mv_polynomial_rename r INL o x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_w_deg; o_THM; REAL_MUL_LZERO] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_DEG_RENAME THEN
  EXISTS_TAC `\i:V. &0` THEN
  ASM_SMT_TAC[ABC_VANISHING_DEG_ZERO_WEIGHT; tr_sum_elim;
    POLY_RING_IMP_POLYNOMIAL; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_VANISHING_W_DEG_WX_RIGHT = prove
 (`!p s (r:A ring) (w:V->real) (i:I).
        abc_witt_w_deg p s r (tr_sum_elim w (abc_witt_wt p)) (&1)
          (tr_mv_polynomial_rename r (INR:I#num->V+(I#num)) o abc_witt_wx r s i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_w_deg; o_THM; REAL_MUL_LID] THEN
  ASM_SMT_TAC[ABC_WITT_SLOT_WX; TR_MV_POLYNOMIAL_RENAME_VAR; ABC_WITT_DEG_X;
    tr_sum_elim; abc_witt_wt]);;

let ABC_VANISHING_DEG_EXTRACT = prove
 (`!p s (r:A ring) (u:num->(S->num)->A) (dl:I->num->(S->num)->A) m d f.
        prime p /\ ~(p = 2) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) d
              (abc_vanishing_extract p s r u dl m f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_extract] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i:S. &0`; `abc_witt_wt p:I#num->real`]
    ABC_WITT_DEG_COEFF_L) THEN
  REWRITE_TAC[ABC_WITT_WEIGHT_ZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [SMT_TAC[ABC_WITT_WAEVAL_IN_CARRIER; IN_POLY_RING_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID]
   (ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`]
      ABC_WITT_DEG_WAEVAL_WT)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_VANISHING_W_ADD_SLOT_IN] THEN
  X_GEN_TAC `i:I` THEN MATCH_MP_TAC ABC_WITT_W_DEG_ADD THEN
  ASM_SIMP_TAC[RING_MUL; ABC_VANISHING_W_RENAME_UNIV;
               ABC_WITT_WX_IN_CARRIER] THEN
  CONJ_TAC THENL
   [SUBST1_TAC(REAL_ARITH `&1 = &0 + &1`) THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_MUL THEN
    ASM_SIMP_TAC[ABC_VANISHING_W_DEG_LEFT; ABC_VANISHING_W_DEG_WX_RIGHT;
                 ABC_VANISHING_W_RENAME_UNIV; ABC_WITT_WX_IN_CARRIER];
    MATCH_MP_TAC ABC_WITT_W_DEG_MONO THEN EXISTS_TAC `&0` THEN
    ASM_SIMP_TAC[ABC_VANISHING_W_DEG_LEFT; REAL_POS]]);;

let ABC_VANISHING_DEG_AFFINE = prove
 (`!p s (r:A ring) d f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) d (abc_vanishing_affine p s r f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_affine] THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID]
   (ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`]
      ABC_WITT_DEG_WAEVAL_WT)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET];
    REWRITE_TAC[abc_count_vec2] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN
    ASM_MESON_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_WX_IN_CARRIER;
                  RING_1];
    REWRITE_TAC[abc_count_vec2] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[ABC_WITT_W_DEG_WX] THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_MONO THEN EXISTS_TAC `&0` THEN
    ASM_SIMP_TAC[ABC_WITT_W_DEG_ONE; REAL_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Tracking the losses.                                                      *)
(* ------------------------------------------------------------------------- *)

let abc_vanishing_with_loss = new_definition
 `abc_vanishing_with_loss p s (r:A ring) (eps:real) (D:real) (L:real)
                          (f:(num#num->num)->A) <=>
        abc_witt_low r (abc_count_x_wt p) ((&1 / &2 - eps / &4) * D - L) f /\
        !e. 0 < e /\ e < p
            ==> abc_witt_low r abc_count_x_base
                  (((&e - &1) / &2 - eps * &e) * D - &e * &s * L)
                  (abc_count_pow_x p s r e f)`;;

let ABC_VANISHING_START_LOSS = prove
 (`!p s (r:A ring) eps D f.
        abc_count_strong p s r eps D f
        ==> abc_vanishing_with_loss p s r eps D (&0) f`,
  ASM_SMT_TAC[abc_count_strong; abc_vanishing_with_loss]);;

let ABC_VANISHING_END_LOSS = prove
 (`!p s (r:A ring) eps D L f.
        ~(s = 0) /\ abc_vanishing_with_loss p s r eps D L f /\
        &0 <= L /\ &2 * &s * L <= eps * D
        ==> abc_vanishing_dir_good p s r eps D f`,
  REWRITE_TAC[abc_vanishing_with_loss; abc_vanishing_dir_good] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ABC_WITT_LOW_MONO THEN
    EXISTS_TAC `(&1 / &2 - eps / &4) * D - L` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 * L <= &s * L` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL];
      ASM_SMT_TAC[]];
    MATCH_MP_TAC ABC_WITT_LOW_MONO THEN
    EXISTS_TAC `((&e - &1) / &2 - eps * &e) * D - &e * &s * L` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&e * (&2 * &s * L) <= &e * (eps * D)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS];
      REAL_ARITH_TAC]]);;

let ABC_VANISHING_X_WT_NONNEG = prove
 (`!p (v:num#num). &0 <= abc_count_x_wt p v`,
  ASM_SMT_TAC[abc_count_x_wt; ABC_WITT_WT_NONNEG]);;

let ABC_VANISHING_X_BASE_NONNEG = prove
 (`!v:num#num. &0 <= abc_count_x_base v`,
  ASM_SMT_TAC[abc_count_x_base]);;

let ABC_VANISHING_W_LOW_LEFT = prove
 (`!p s (r:A ring) (w:V->real) (v:W->real) d x.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_low p s r w d x
        ==> abc_witt_w_low p s r (tr_sum_elim w v) d
              (tr_mv_polynomial_rename r INL o x)`,
  ASM_SMT_TAC[abc_witt_w_low; o_THM; ABC_WITT_LOW_RENAME; tr_sum_elim;
    POLY_RING_IMP_POLYNOMIAL; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_VANISHING_W_LOW_WX_RIGHT = prove
 (`!p s (r:A ring) (w:V->real).
        abc_witt_w_low p s r (tr_sum_elim w (abc_count_x_wt p)) (&1)
          (tr_mv_polynomial_rename r (INR:num#num->V+(num#num)) o
           abc_witt_wx r s 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_w_low; o_THM; REAL_MUL_LID] THEN
  ASM_SMT_TAC[ABC_WITT_SLOT_WX; TR_MV_POLYNOMIAL_RENAME_VAR; ABC_WITT_LOW_X;
    tr_sum_elim; abc_count_x_wt; abc_witt_wt]);;

let ABC_VANISHING_SUM_ELIM_NONNEG = prove
 (`!(w:V->real) (v:W->real).
        (!i. &0 <= w i) /\ (!i. &0 <= v i) ==> !i. &0 <= tr_sum_elim w v i`,
  ASM_SMT_TAC[sum_INDUCT; tr_sum_elim]);;

let ABC_VANISHING_LOW_EXTRACT = prove
 (`!p s (r:A ring) (w:S->real) (u:num->(S->num)->A)
    (dl:num->num->(S->num)->A) m d f.
        prime p /\ ~(p = 2) /\ (!i. &0 <= w i) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        dl 0 IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        abc_witt_w_low p s r w (&1) (dl 0) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r (abc_count_x_wt p) d f
        ==> abc_witt_low r (abc_count_x_wt p) (d - abc_witt_weight w m)
              (abc_vanishing_extract p s r u dl m f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_extract] THEN
  MATCH_MP_TAC ABC_WITT_LOW_COEFF_L THEN CONJ_TAC THENL
   [SMT_TAC[ABC_WITT_WAEVAL_IN_CARRIER; IN_POLY_RING_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID]
   (ISPECL [`s:num`; `r:A ring`; `r:A ring`; `I:A->A`]
      ABC_WITT_LOW_WAEVAL)) THEN
  EXISTS_TAC `abc_count_x_wt p` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_VANISHING_W_ADD_SLOT_IN] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ABC_COUNT_SLOT_WP]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[abc_count_x_wt] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_LOW_ANY; ABC_VANISHING_SUM_ELIM_NONNEG;
    ABC_VANISHING_X_WT_NONNEG] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `abc_witt_w_low p s r (tr_sum_elim (w:S->real) (abc_count_x_wt p)) (&1)
      (ring_add (abc_witt_w p s (poly_ring r (:S+(num#num))))
        (ring_mul (abc_witt_w p s (poly_ring r (:S+(num#num))))
           (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o u)
           (tr_mv_polynomial_rename r (INR:num#num->S+(num#num)) o
            abc_witt_wx r s 0))
        (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o
         (dl:num->num->(S->num)->A) 0))`
  MP_TAC THENL
   [MATCH_MP_TAC ABC_WITT_W_LOW_ADD THEN
    ASM_SIMP_TAC[RING_MUL; ABC_VANISHING_W_RENAME_UNIV;
                 ABC_WITT_WX_IN_CARRIER] THEN
    CONJ_TAC THENL
     [SUBST1_TAC(REAL_ARITH `&1 = &0 + &1`) THEN
      MATCH_MP_TAC ABC_WITT_W_LOW_MUL THEN
      ASM_SIMP_TAC[ABC_WITT_W_LOW_ANY; ABC_VANISHING_W_LOW_WX_RIGHT;
        ABC_VANISHING_W_RENAME_UNIV; ABC_WITT_WX_IN_CARRIER;
        ABC_VANISHING_SUM_ELIM_NONNEG; ABC_VANISHING_X_WT_NONNEG];
      MATCH_MP_TAC ABC_VANISHING_W_LOW_LEFT THEN ASM_REWRITE_TAC[]];
    ASM_SMT_TAC[abc_witt_w_low; abc_witt_wt]]);;

let ABC_VANISHING_LOW_POW_X_EXTRACT = prove
 (`!p s (r:A ring) (w:S->real) (u:num->(S->num)->A)
    (dl:num->num->(S->num)->A) m b e f.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        (!i. &0 <= w i) /\ 0 < e /\ e < p /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. i < 2
             ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        abc_witt_w_low p s r w (&1) (dl 0) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_low r abc_count_x_base b (abc_count_pow_x p s r e f)
        ==> abc_witt_low r abc_count_x_base
              (b - &e * &s * abc_witt_weight w m)
              (abc_count_pow_x p s r e (abc_vanishing_extract p s r u dl m f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`]
    (INST_TYPE [`:num`,`:V`] ABC_WITT_WX_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [abc_count_pow_x] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (INST_TYPE [`:num#num`,`:T`] ABC_VANISHING_WAEVAL_EXTRACT_POLY_SLOT) o
     rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[abc_count_vec2] THEN
    ASM_SMT_TAC[RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MP_TAC(ISPECL [`r:A ring`; `\i:S. (&e * &s) * (w:S->real) i`;
                 `abc_count_x_base`] ABC_WITT_LOW_COEFF_L) THEN
  REWRITE_TAC[ABC_WITT_WEIGHT_SMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [SMT_TAC[ABC_WITT_WAEVAL_IN_CARRIER; IN_POLY_RING_CARRIER];
    ALL_TAC] THEN
  W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(rand w,
   `abc_witt_waeval (r,poly_ring r (:S+(num#num))) (poly_const r)
      (abc_count_vec2
        (ring_add (abc_witt_w p s (poly_ring r (:S+(num#num))))
          (ring_mul (abc_witt_w p s (poly_ring r (:S+(num#num))))
            (ring_pow (abc_witt_w p s (poly_ring r (:S+(num#num))))
              (tr_mv_polynomial_rename r (INR:num#num->S+(num#num)) o
               abc_witt_wx r s 0) e)
            (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o
             (u:num->(S->num)->A)))
          (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o
           (dl:num->num->(S->num)->A) 0))
        (ring_add (abc_witt_w p s (poly_ring r (:S+(num#num))))
          (ring_mul (abc_witt_w p s (poly_ring r (:S+(num#num))))
            (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o u)
            (tr_mv_polynomial_rename r (INR:num#num->S+(num#num)) o
             abc_witt_wx r s 1))
          (tr_mv_polynomial_rename r (INL:S->S+(num#num)) o dl 1)))
      (f:(num#num->num)->A)`)) SUBST1_TAC) THENL
   [MATCH_MP_TAC ABC_COUNT_PULL_SLOT_EQ THEN EXISTS_TAC `s:num` THEN
    ASM_SIMP_TAC[ABC_VANISHING_W_ADD_SLOT_IN] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    AP_THM_TAC THEN REWRITE_TAC[abc_count_vec2] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[MATCH_MP ABC_VANISHING_STABILITY_W_MAP_OPS
        (SPEC_ALL TR_MV_POLYNOMIAL_RENAME_HOMOMORPHISM)] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW; ABC_VANISHING_W_RENAME_UNIV];
      SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:S+(num#num)`,`:V`] ABC_VANISHING_STABILITY) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; ABC_VANISHING_W_RENAME_UNIV;
               ARITH_RULE `0 < 2 /\ 1 < 2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_VANISHING_SUM_ELIM_NONNEG THEN
    ASM_SIMP_TAC[ABC_VANISHING_X_BASE_NONNEG; REAL_LE_MUL; REAL_POS];
    ASM_SMT_TAC[o_THM; ABC_WITT_SLOT_WX; TR_MV_POLYNOMIAL_RENAME_VAR;
      ABC_WITT_LOW_X; tr_sum_elim; abc_count_x_base];
    MATCH_MP_TAC ABC_VANISHING_W_LOW_LEFT THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 2`] THEN
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `w:S->real`; `&1`;
                   `(dl:num->num->(S->num)->A) 0`; `&e * &s`]
      ABC_WITT_W_LOW_SCALED) THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_LE_MUL; REAL_POS]]);;

let ABC_VANISHING_LOSS_EXTRACT = prove
 (`!p s (r:A ring) eps D L (w:S->real) (u:num->(S->num)->A)
    (dl:num->num->(S->num)->A) m f.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        (!i. &0 <= w i) /\
        u IN ring_carrier(abc_witt_w p s (poly_ring r (:S))) /\
        (!i. i < 2
             ==> dl i IN ring_carrier(abc_witt_w p s (poly_ring r (:S)))) /\
        abc_witt_w_low p s r w (&1) (dl 0) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_vanishing_with_loss p s r eps D L f
        ==> abc_vanishing_with_loss p s r eps D (L + abc_witt_weight w m)
              (abc_vanishing_extract p s r u dl m f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_vanishing_with_loss] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(a:real) - (b + c) = (a - b) - c`] THEN
    MATCH_MP_TAC ABC_VANISHING_LOW_EXTRACT THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < 2`];
    X_GEN_TAC `e:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `(x:real) - e * s * (l + w) = (x - e * s * l) - e * s
      * w`; ABC_VANISHING_LOW_POW_X_EXTRACT]]);;

let ABC_VANISHING_LOSS_SLICE = prove
 (`!p s (r:A ring) eps D L n f.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_vanishing_with_loss p s r eps D L f
        ==> abc_vanishing_with_loss p s r eps D L
              (abc_vanishing_slice p s r n f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_slice] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `eps:real`; `D:real`;
                 `L:real`; `\i:1#num. &0`; `abc_witt_wx (r:A ring) s one`;
                 `\i:num. ring_0(abc_witt_w p s (poly_ring (r:A ring) (:1#num)))`;
                 `n:1#num->num`; `f:(num#num->num)->A`]
    ABC_VANISHING_LOSS_EXTRACT) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; ABC_WITT_WEIGHT_ZERO; REAL_ADD_RID;
               ABC_WITT_WX_IN_CARRIER; RING_0; ABC_WITT_W_LOW_ZERO]);;

let ABC_VANISHING_MATRIX_MAP_MUL = prove
 (`!p s (r:A ring) (c:num->num->num->A) d.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2
               ==> c a b IN ring_carrier(abc_witt_w p s r) /\
                   d a b IN ring_carrier(abc_witt_w p s r))
        ==> rmatrix_mul (abc_witt_w p s (poly_ring r (:V)))
              {j | j < 2} {j | j < 2} {j | j < 2}
              (rmatrix_map (\y:num->A. (poly_const r:A->(V->num)->A) o y)
                           {j | j < 2} {j | j < 2} c)
              (rmatrix_map (\y:num->A. (poly_const r:A->(V->num)->A) o y)
                           {j | j < 2} {j | j < 2} d) =
            rmatrix_map (\y:num->A. (poly_const r:A->(V->num)->A) o y)
              {j | j < 2} {j | j < 2}
              (rmatrix_mul (abc_witt_w p s r) {j | j < 2} {j | j < 2}
                           {j | j < 2} c d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[rmatrix_mul; rmatrix_map; RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `i < 2` THEN ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `j < 2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o ISPECL
   [`\k. ring_mul (abc_witt_w p s (r:A ring)) ((c:num->num->num->A) i k)
                  ((d:num->num->num->A) k j)`; `{k:num | k < 2}`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[o_THM; RESTRICTION;
    RING_HOMOMORPHISM_MUL]);;

let ABC_VANISHING_APPLY_INV = prove
 (`!p s (r:A ring) (c:num->num->num->A) d (dt:num->num->(V->num)->A) i.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2
               ==> c a b IN ring_carrier(abc_witt_w p s r) /\
                   d a b IN ring_carrier(abc_witt_w p s r)) /\
        rmatrix_mul (abc_witt_w p s r) {j | j < 2} {j | j < 2} {j | j < 2}
                    c d =
        rmatrix_1 (abc_witt_w p s r) {j | j < 2} /\
        (!j. j < 2 ==> dt j IN ring_carrier(abc_witt_w p s (poly_ring r (:V)))) /\
        i < 2
        ==> rmatrix_apply (abc_witt_w p s (poly_ring r (:V)))
              {j | j < 2} {j | j < 2}
              (rmatrix_map (\y:num->A. (poly_const r:A->(V->num)->A) o y)
                           {j | j < 2} {j | j < 2} c)
              (rmatrix_apply (abc_witt_w p s (poly_ring r (:V)))
                 {j | j < 2} {j | j < 2}
                 (rmatrix_map (\y:num->A. (poly_const r:A->(V->num)->A) o y)
                              {j | j < 2} {j | j < 2} d) dt) i =
            dt i`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COUNT_PULL_APPLY_ASSOC o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RMATRIX_MAP_COMPONENT;
                 ABC_WITT_W_CONST_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ABC_VANISHING_MATRIX_MAP_MUL] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`] ABC_WITT_W_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RMATRIX_MAP_1 th]) THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (abc_witt_w p s (poly_ring (r:A ring) (:V))) {j | j < 2}
      (\j. if j = i then (dt:num->num->(V->num)->A) i
           else ring_0 (abc_witt_w p s (poly_ring r (:V))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_1_COMPONENT; RING_MUL_LID;
     RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]);;

let ABC_VANISHING_LOSS_PULL_SCALED_DIFF = prove
 (`!p s (r:A ring) eps D c f v n.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        (?d. (!a b. a < 2 /\ b < 2
                    ==> d a b IN ring_carrier(abc_witt_w p s r)) /\
             rmatrix_mul (abc_witt_w p s r) {j | j < 2} {j | j < 2} {j | j < 2}
                         c d =
             rmatrix_1 (abc_witt_w p s r) {j | j < 2}) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_vanishing_with_loss p s r eps D (&0) (abc_count_pull p s r c f) /\
        v IN ring_carrier(abc_witt_w p s r) /\ FINITE(monomial_vars n)
        ==> abc_vanishing_with_loss p s r eps D
              (abc_witt_weight (abc_witt_wt p) n)
              (abc_count_pull p s r c (abc_vanishing_scaled_diff p s r v n f))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_vanishing_scaled_diff] THEN
  ABBREV_TAC
   `dt = abc_count_vec2 (abc_witt_wx (r:A ring) s one)
           (ring_0 (abc_witt_w p s (poly_ring r (:1#num))))` THEN
  SUBGOAL_THEN
   `!i. (dt:num->num->(1#num->num)->A) i IN
        ring_carrier(abc_witt_w p s (poly_ring r (:1#num))) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (dt i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_count_vec2; ABC_WITT_WX_IN_CARRIER; RING_0; ABC_WITT_W_LOW_WX;
     ABC_WITT_W_LOW_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `eta_v = rmatrix_apply (abc_witt_w p s (poly_ring r (:1#num)))
            {j | j < 2} {j | j < 2}
            (rmatrix_map (\y:num->A. poly_const r o y) {j | j < 2} {j | j < 2}
                         (d:num->num->num->A))
            (dt:num->num->(1#num->num)->A)` THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (eta_v:num->num->(1#num->num)->A) i =
            ring_sum (abc_witt_w p s (poly_ring r (:1#num))) {j | j < 2}
              (\j. ring_mul (abc_witt_w p s (poly_ring r (:1#num)))
                     (poly_const r o d i j) (dt j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "eta_v" THEN
    ASM_SIMP_TAC[ABC_VANISHING_APPLY_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
                 `(poly_const (r:A ring):A->(1#num->num)->A) o (v:num->A)`;
                 `dt:num->num->(1#num->num)->A`;
                 `eta_v:num->num->(1#num->num)->A`; `n:1#num->num`;
                 `c:num->num->num->A`; `f:(num#num->num)->A`]
    ABC_VANISHING_PULL_EXTRACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_CONST_IN_CARRIER; RING_SUM] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "eta_v" THEN
    MATCH_MP_TAC ABC_VANISHING_APPLY_INV THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBST1_TAC(REAL_ARITH
   `abc_witt_weight (abc_witt_wt p) (n:1#num->num) =
    &0 + abc_witt_weight (abc_witt_wt p) n`) THEN
  MATCH_MP_TAC ABC_VANISHING_LOSS_EXTRACT THEN
  ASM_SIMP_TAC[ABC_WITT_WT_NONNEG; ABC_WITT_W_CONST_IN_CARRIER;
    ABC_COUNT_PULL_SLOT; ARITH_RULE `0 < 2`; RING_SUM] THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:num->num->num->A) 0 j IN ring_carrier(abc_witt_w p s r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH_RULE `0 < 2`]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; ABC_WITT_W_CONST_IN_CARRIER]; ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `&1 = &0 + &1`) THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_MUL THEN
  ASM_SIMP_TAC[ABC_WITT_W_LOW_MAP_C; ABC_WITT_W_CONST_IN_CARRIER]);;
