(* ========================================================================= *)
(* Translation bounds: translation by a formal increment respects the        *)
(* grading, so the invariant derivatives adjust weight bounds by the weight  *)
(* of the derivative (paragraph 2 of the paper).                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_translate.ml and                              *)
(*   ABC/abc_witt_weights_coeff_l.ml: the weight on the two blocks of        *)
(*   abc_witt_coadd p s r f is tr_sum_elim w w; statements assume            *)
(*   prime p /\ ~(p = 2) and f in abc_witt_wp r s.                           *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 18 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_translate.ml";;
needs "ABC/abc_witt_bounds.ml";;
needs "ABC/abc_witt_weights_coeff_l.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_W_DEG_RENAME_WX = prove
 (`!p s (r:A ring) (v:V->real) i.
        abc_witt_w_deg p s r
          (tr_sum_elim (abc_witt_scaled_wt p v) (abc_witt_scaled_wt p v)) (v i)
          (tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o abc_witt_wx r s i) /\
        abc_witt_w_deg p s r
          (tr_sum_elim (abc_witt_scaled_wt p v) (abc_witt_scaled_wt p v)) (v i)
          (tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_deg; o_THM; abc_witt_wx; TR_MV_POLYNOMIAL_RENAME_VAR; ABC_WITT_DEG_X;
    tr_sum_elim; abc_witt_scaled_wt; abc_witt_wt; SND]);;

let ABC_WITT_W_LOW_RENAME_WX = prove
 (`!p s (r:A ring) (v:V->real) i.
        abc_witt_w_low p s r
          (tr_sum_elim (abc_witt_scaled_wt p v) (abc_witt_scaled_wt p v)) (v i)
          (tr_mv_polynomial_rename r (INR:V#num->(V#num)+(V#num)) o abc_witt_wx r s i) /\
        abc_witt_w_low p s r
          (tr_sum_elim (abc_witt_scaled_wt p v) (abc_witt_scaled_wt p v)) (v i)
          (tr_mv_polynomial_rename r (INL:V#num->(V#num)+(V#num)) o abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_low; o_THM; abc_witt_wx; TR_MV_POLYNOMIAL_RENAME_VAR; ABC_WITT_LOW_X;
    tr_sum_elim; abc_witt_scaled_wt; abc_witt_wt; SND]);;

(* ------------------------------------------------------------------------- *)
(* Formal translation and scaled weights.                                    *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_COADD_SCALED = prove
 (`!p s (r:A ring) (v:V->real) d f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_scaled_wt p v) d f
        ==> abc_witt_deg r (tr_sum_elim (abc_witt_scaled_wt p v)
                                        (abc_witt_scaled_wt p v)) d
                         (abc_witt_coadd p s r f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd] THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID; RING_HOMOMORPHISM_I]
   (ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`]
      ABC_WITT_DEG_WAEVAL_SCALED)) THEN
  EXISTS_TAC `v:V->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RING_ADD; ABC_WITT_RENAME_WX_IN_CARRIER];
    ASM_SMT_TAC[ABC_WITT_W_DEG_ADD; ABC_WITT_RENAME_WX_IN_CARRIER; ABC_WITT_W_DEG_RENAME_WX]]);;
let ABC_WITT_LOW_COADD_SCALED = prove
 (`!p s (r:A ring) (v:V->real) d f.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_low r (abc_witt_scaled_wt p v) d f
        ==> abc_witt_low r (tr_sum_elim (abc_witt_scaled_wt p v)
                                        (abc_witt_scaled_wt p v)) d
                         (abc_witt_coadd p s r f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_coadd] THEN
  MATCH_MP_TAC(REWRITE_RULE[I_O_ID; RING_HOMOMORPHISM_I]
   (ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`]
      ABC_WITT_LOW_WAEVAL_SCALED)) THEN
  EXISTS_TAC `v:V->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
    ASM_SIMP_TAC[RING_ADD; ABC_WITT_RENAME_WX_IN_CARRIER];
    ASM_SMT_TAC[ABC_WITT_W_LOW_ADD; ABC_WITT_RENAME_WX_IN_CARRIER; ABC_WITT_W_LOW_RENAME_WX]]);;

let ABC_WITT_DEG_INV_DERIV_SCALED = prove
 (`!p s (r:A ring) (v:V->real) d f m.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_scaled_wt p v) d f
        ==> abc_witt_deg r (abc_witt_scaled_wt p v)
              (d - abc_witt_weight (abc_witt_scaled_wt p v) m)
              (abc_witt_inv_deriv p s r m f)`,
  ASM_SMT_TAC[abc_witt_inv_deriv; ABC_WITT_DEG_COEFF_L; POLY_RING_IMP_POLYNOMIAL; abc_witt_coadd;
    ABC_WITT_WAEVAL_IN_CARRIER; ABC_WITT_DEG_COADD_SCALED]);;
let ABC_WITT_LOW_INV_DERIV_SCALED = prove
 (`!p s (r:A ring) (v:V->real) d f m.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_low r (abc_witt_scaled_wt p v) d f
        ==> abc_witt_low r (abc_witt_scaled_wt p v)
              (d - abc_witt_weight (abc_witt_scaled_wt p v) m)
              (abc_witt_inv_deriv p s r m f)`,
  ASM_SMT_TAC[abc_witt_inv_deriv; ABC_WITT_LOW_COEFF_L; POLY_RING_IMP_POLYNOMIAL; abc_witt_coadd;
    ABC_WITT_WAEVAL_IN_CARRIER; ABC_WITT_LOW_COADD_SCALED]);;

let ABC_WITT_HOMOG_INV_DERIV_SCALED = prove
 (`!p s (r:A ring) (v:V->real) d f m.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_homog r (abc_witt_scaled_wt p v) d f
        ==> abc_witt_homog r (abc_witt_scaled_wt p v)
              (d - abc_witt_weight (abc_witt_scaled_wt p v) m)
              (abc_witt_inv_deriv p s r m f)`,
  ASM_SIMP_TAC[ABC_WITT_HOMOG_OF; ABC_WITT_DEG_INV_DERIV_SCALED; ABC_WITT_LOW_INV_DERIV_SCALED;
    ABC_WITT_HOMOG_DEG; ABC_WITT_HOMOG_LOW]);;

(* ------------------------------------------------------------------------- *)
(* The slot weights.                                                         *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_INV_DERIV = prove
 (`!p s (r:A ring) d (f:(V#num->num)->A) m.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p)
              (d - abc_witt_weight (abc_witt_wt p) m)
              (abc_witt_inv_deriv p s r m f)`,
  REWRITE_TAC[ABC_WITT_WT_AS_SCALED; ABC_WITT_DEG_INV_DERIV_SCALED]);;
let ABC_WITT_LOW_INV_DERIV = prove
 (`!p s (r:A ring) d (f:(V#num->num)->A) m.
        prime p /\ ~(p = 2) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_low r (abc_witt_wt p) d f
        ==> abc_witt_low r (abc_witt_wt p)
              (d - abc_witt_weight (abc_witt_wt p) m)
              (abc_witt_inv_deriv p s r m f)`,
  REWRITE_TAC[ABC_WITT_WT_AS_SCALED; ABC_WITT_LOW_INV_DERIV_SCALED]);;

let ABC_WITT_WP_IN_FULL_TB = prove
 (`!(r:A ring) s (f:(V#num->num)->A).
        f IN ring_carrier(abc_witt_wp r s)
        ==> f IN ring_carrier(poly_ring r (:V#num))`,
  SIMP_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;
