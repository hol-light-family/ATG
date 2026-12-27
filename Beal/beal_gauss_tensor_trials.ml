(* ========================================================================= *)
(* Tensor presentations of trials and batches: the tap labels of a trial     *)
(* (with the backs of a product presentation) placed alongside the tensor    *)
(* product of its coefficient families give a family of polynomials (the     *)
(* tape); its total is the polynomial tensor whose price at a good price is  *)
(* the ordinary price of the backed body of the trial, and the same for the  *)
(* batches (powers restricted to a set of assignment words).                 *)
(*                                                                           *)
(*   beal_gauss_trial_gears ka nu tt   the gears: the tensor product of the  *)
(*                                     coefficient families of the sites     *)
(*   beal_gauss_trial_listen tt R r    the tap of the trial with the backs   *)
(*   beal_gauss_trial_tape ka nu tt R r           the tape                   *)
(*   beal_gauss_trial_batch_tape ka nu tt R r n   its batch for words of     *)
(*                                                length n                   *)
(* Theorems: BEAL_GAUSS_TRIAL_GEARS_UNIT (an index at which the coefficients *)
(* of the gears are 1), _LISTEN_SEP (the view separates), _TAPE_NE,          *)
(* _BATCH_TAPE_NE (the totals are not zero), _TAPE_COEFF_INT, _TAPE_INT,     *)
(* _BATCH_TAPE_INT (the coefficients and the totals are integral             *)
(* polynomials), _GEARS_GEN, _TAPE_GEN (generating families of the sum of    *)
(* the legs of the trial and of its backed body), _TAPE_ORD,                 *)
(* _BATCH_TAPE_ORD (the ordinary prices as prices of the totals).            *)
(*                                                                           *)
(* Encoding (families, bodies, batches: Beal/beal_cone_family.ml,            *)
(* Beal/beal_cone_body.ml, Beal/beal_cone_batch.ml, Beal/beal_cone_price.ml; *)
(* trials: Beal/beal_gauss_trial.ml, Beal/beal_gauss_valid.ml).              *)
(* - A family of polynomials on X is a pair of the type                      *)
(*   (real^2)layout#(idx->idx->(idx->num)->A) (beal_fam at the type of the   *)
(*   polynomials) with beal_cone_fam (poly_ring ka nu) X; the variables nu   *)
(*   are a set of idx, as for every trial. beal_gauss_trial_gears, _tape,    *)
(*   _batch_tape take the field ka and the set nu (the products are          *)
(*   ring_product in poly_ring ka nu).                                       *)
(* - The gears are beal_cone_fam_tpi over the finite set                     *)
(*   beal_gauss_trial_s tt of the families beal_cone_fam_atom (site s)       *)
(*   (idx s) (coeff s); their format beal_cone_fam_idx is the set            *)
(*   ixpi S idx of codes.                                                    *)
(* - beal_gauss_trial_listen is rh_view_sup of the tap of the trial and      *)
(*   beal_cone_rows_backs R r.                                               *)
(* - beal_gauss_trial_batch_tape: as for beal_cone_fam_batch, a family does  *)
(*   not carry its set of assignments, so the batch of the tape depends on n *)
(*   only; the set s of words (s SUBSET ixpow X n, words as codes) appears   *)
(*   where the total is taken (beal_cone_fam_total (poly_ring ka nu) s) and  *)
(*   where the body of the batch is formed (beal_cone_body_batch).           *)
(* - That a total is not zero is: some index of the format has a total       *)
(*   different from poly_0 ka (the form of the hypothesis of                 *)
(*   BEAL_GAUSS_DOMINATES_POLY_LE and BEAL_GAUSS_CORE_PF_SIGN); 1 is         *)
(*   poly_1 ka.                                                              *)
(* - Over an arena a and a price p the coefficients of the gears are mapped  *)
(*   by beal_cone_fam_map_coeff with                                         *)
(*   beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w; the price of the *)
(*   total is beal_gauss_poly ka nu a p L P w with L the layout and P the    *)
(*   total of the tape.                                                      *)
(* - Rows R on X are R with beal_cone_rows R /\                              *)
(*   beal_cone_rows_carrier R = X.                                           *)
(* - The proofs of BEAL_GAUSS_TRIAL_TAPE_ORD and _BATCH_TAPE_ORD use the     *)
(*   cost law BEAL_CONE_COSTS_ORD_EQ of Beal/beal_cone.ml.                   *)
(* - The typing is explicit: field ka (needed for 1 <> 0 and for the subring *)
(*   of integral polynomials), the trial, FINITE nu, FINITE X, the rows, the *)
(*   price model and the arena, indices in the format, x IN X,               *)
(*   s SUBSET ixpow X n. BEAL_GAUSS_TRIAL_LISTEN_SEP needs no hypothesis on  *)
(*   the rows.                                                               *)
(* - The typing of the constants: BEAL_GAUSS_TRIAL_GEARS (a family of        *)
(*   polynomials on X), BEAL_GAUSS_TRIAL_LISTEN (a view on X).               *)
(* Inputs: Beal/beal_cone_batch.ml (beal_cone_fam_batch,                     *)
(* BEAL_CONE_BODY_GEN_SUM, BEAL_CONE_BODY_GEN_BATCH, and the totals of view  *)
(* tmul t and of its batches: BEAL_CONE_FAM_TOTAL_VIEW_TMUL_ENCODE,          *)
(* _TOTAL_VIEW_TMUL_MAP, _TOTAL_BATCH_ENCODE, _TOTAL_BATCH_MAP),             *)
(* Beal/beal_gauss_valid.ml (beal_gauss_trial_body),                         *)
(* Beal/beal_gauss_coefficients.ml (beal_gauss_poly), Beal/beal_cone.ml (the *)
(* cost laws), Beal/beal_cone_costs.ml and Beal/beal_cone_costs_b.ml.        *)
(* Auxiliary lemmas (10, prefix BEAL_GAUSS_TENSOR_TRIALS_): the format and   *)
(* coefficients of the gears and of the tape, the format, layout and         *)
(* coefficients of a batch of a family (_GEARS_IDX, _GEARS_COEFF, _TAPE_IDX, *)
(* _TAPE_COEFF, _BATCH_IDX, _BATCH_LAY, _BATCH_COEFF), _TAPE_MAP_LAY (the    *)
(* layout of the tape with its coefficients mapped), _POLY_1_NE,             *)
(* _LISTEN_ENCODE (carrier, separation and encoding of the view); _SUM_BODY  *)
(* (the sum of the legs at their sites is a body) stands in                  *)
(* Beal/beal_gauss_valid.ml.                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_batch.ml";;
needs "Beal/beal_gauss_valid.ml";;
needs "Beal/beal_gauss_coefficients.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The gears: the tensor product of the coefficient families of the sites.   *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_trial_gears = new_definition
 `beal_gauss_trial_gears (ka:A ring) (nu:idx->bool) (tt:beal_gtrial) =
    beal_cone_fam_tpi (poly_ring ka nu) (beal_gauss_trial_s tt)
      (\s. beal_cone_fam_atom (beal_gauss_trial_site tt s)
                              (beal_gauss_trial_idx tt s)
                              (beal_gauss_trial_coeff tt s))`;;

(* The gears are a family of polynomials on X                                *)
let BEAL_GAUSS_TRIAL_GEARS = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial ka nu X tt
        ==> beal_cone_fam (poly_ring ka nu) X (beal_gauss_trial_gears ka nu tt)`,
  REWRITE_TAC[beal_gauss_trial_gears; BEAL_CONE_BATCH_TPI_FAM]);;

(* The format of the gears is the set of the choices of one index at every   *)
(* site                                                                      *)
let BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial ka nu X tt
        ==> beal_cone_fam_idx (beal_gauss_trial_gears ka nu tt) =
            ixpi (beal_gauss_trial_s tt) (beal_gauss_trial_idx tt)`,
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_FIN_S; beal_gauss_trial_gears; beal_cone_fam_idx;
    beal_cone_fam_tpi; beal_cone_fam_lay; beal_cone_fam_atom;
    TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPI_EQ; BEAL_GAUSS_TRIAL_FIN_IDX;
    TR_TENSOR_LAYOUT_REL_ATOM]);;

(* The coefficients of the gears                                             *)
let BEAL_GAUSS_TENSOR_TRIALS_GEARS_COEFF = prove
 (`!(ka:A ring) nu (tt:beal_gtrial) x p.
        beal_cone_fam_coeff (beal_gauss_trial_gears ka nu tt) x p =
        ring_product (poly_ring ka nu) (beal_gauss_trial_s tt)
          (\s. beal_gauss_trial_coeff tt s
                 (ixapp (beal_gauss_trial_s tt) p s) x)`,
  REWRITE_TAC[beal_gauss_trial_gears; beal_cone_fam_coeff; beal_cone_fam_tpi;
              beal_cone_fam_atom]);;

let BEAL_GAUSS_TRIAL_GEARS_UNIT = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial ka nu X tt
        ==> ?kk. kk IN beal_cone_fam_idx (beal_gauss_trial_gears ka nu tt) /\
                 !x. x IN X
                     ==> beal_cone_fam_coeff (beal_gauss_trial_gears ka nu tt)
                                             x kk = poly_1 ka`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX) THEN
  SUBGOAL_THEN
   `?kk:idx->idx.
        !s. s IN beal_gauss_trial_s tt
            ==> kk s IN beal_gauss_trial_idx tt s /\
                !x. x IN X
                    ==> beal_gauss_trial_coeff tt s (kk s) x = poly_1 (ka:A ring)`
  (X_CHOOSE_TAC `kk:idx->idx`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_UNIT];
    ALL_TAC] THEN
  EXISTS_TAC `ixfun (beal_gauss_trial_s (tt:beal_gtrial)) (kk:idx->idx)` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; BEAL_GAUSS_TENSOR_TRIALS_GEARS_COEFF;
    POLY_RING_CLAUSES; RING_PRODUCT_EQ_1; TR_BASIC_IXAPP_IXFUN]);;

(* ------------------------------------------------------------------------- *)
(* Listening: the tap with the backs; the tape and its batches.              *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_trial_listen = new_definition
 `beal_gauss_trial_listen (tt:beal_gtrial) (R:beal_rows) (r:real) =
    rh_view_sup (beal_gauss_trial_tap tt) (beal_cone_rows_backs R r)`;;

(* beal_gauss_trial_listen is a view on X *)
let BEAL_GAUSS_TRIAL_LISTEN = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r.
        beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> rh_view_carrier (beal_gauss_trial_listen tt R r) = X`,
  ASM_SMT_TAC[beal_gauss_trial_listen; RH_VIEW_REL_SUP; BEAL_GAUSS_TRIAL_TAP;
    BEAL_CONE_ROWS_BACKS]);;

(* The view separates (the hypotheses on the rows are not needed) *)
let BEAL_GAUSS_TRIAL_LISTEN_SEP = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r.
        beal_gauss_trial ka nu X tt
        ==> rh_view_separates (beal_gauss_trial_listen tt R r)`,
  ASM_SMT_TAC[rh_view_separates; beal_gauss_trial_listen; RH_VIEW_REL_SUP;
    BEAL_GAUSS_TRIAL_SEP; RH_VIEW_REL_IN; BEAL_GAUSS_TRIAL_TAP]);;

let beal_gauss_trial_tape = new_definition
 `beal_gauss_trial_tape (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                        (R:beal_rows) (r:real) =
    beal_cone_fam_tmul (poly_ring ka nu)
      (beal_cone_fam_view (poly_ring ka nu) (beal_gauss_trial_listen tt R r))
      (beal_gauss_trial_gears ka nu tt)`;;

(* The batch of the tape (the family does not depend on the set s of words) *)
let beal_gauss_trial_batch_tape = new_definition
 `beal_gauss_trial_batch_tape (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                              (R:beal_rows) (r:real) (n:num) =
    beal_cone_fam_batch (poly_ring ka nu)
                        (beal_gauss_trial_tape ka nu tt R r) n`;;

(* The format of the tape: pairs of a point of the space of the view and     *)
(* an index of the gears                                                     *)
let BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r.
        beal_gauss_trial ka nu X tt /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> beal_cone_fam_idx (beal_gauss_trial_tape ka nu tt R r) =
            ixprod (rh_view_space (beal_gauss_trial_listen tt R r))
                   (beal_cone_fam_idx (beal_gauss_trial_gears ka nu tt))`,
  ASM_SMT_TAC[beal_gauss_trial_tape; beal_cone_fam_idx; beal_cone_fam_tmul;
    beal_cone_fam_lay; beal_cone_fam_view; beal_cone_fam_basis;
    TR_TENSOR_LAYOUT_REL_PROD; BEAL_CONE_TAP_ENCODE; BEAL_GAUSS_TRIAL_LISTEN]);;

(* The coefficients of the tape                                              *)
let BEAL_GAUSS_TENSOR_TRIALS_TAPE_COEFF = prove
 (`!(ka:A ring) nu (tt:beal_gtrial) R r x j.
        beal_cone_fam_coeff (beal_gauss_trial_tape ka nu tt R r) x j =
        ring_mul (poly_ring ka nu)
          (if rh_view_encode (beal_gauss_trial_listen tt R r) x = ixfst j
           then ring_1 (poly_ring ka nu) else ring_0 (poly_ring ka nu))
          (beal_cone_fam_coeff (beal_gauss_trial_gears ka nu tt) x (ixsnd j))`,
  REWRITE_TAC[beal_gauss_trial_tape; beal_cone_fam_tmul; beal_cone_fam_coeff;
              beal_cone_fam_view; beal_cone_fam_basis]);;

(* The format, the layout and the coefficients of a batch of a family        *)
let BEAL_GAUSS_TENSOR_TRIALS_BATCH_IDX = prove
 (`!(k:A ring) t (n:num).
        beal_cone_fam_idx (beal_cone_fam_batch k t n) =
        ixpow (beal_cone_fam_idx t) n`,
  SIMP_TAC[beal_cone_fam_batch; beal_cone_fam_idx; beal_cone_fam_tpi;
    beal_cone_fam_lay; beal_cone_fam_comap; ixpow; TR_TENSOR_LAYOUT_REL_PI;
    FINITE_NUMSEG_LT]);;

let BEAL_GAUSS_TENSOR_TRIALS_BATCH_LAY = prove
 (`!(k:A ring) t (n:num).
        beal_cone_fam_lay (beal_cone_fam_batch k t n) =
        tr_tensor_layout_pow (beal_cone_fam_lay t) n`,
  REWRITE_TAC[beal_cone_fam_batch; beal_cone_fam_tpi; tr_tensor_layout_pow;
              beal_cone_fam_lay; beal_cone_fam_comap]);;

let BEAL_GAUSS_TENSOR_TRIALS_BATCH_COEFF = prove
 (`!(k:A ring) t (n:num) w j.
        beal_cone_fam_coeff (beal_cone_fam_batch k t n) w j =
        ring_product k {i:num | i < n}
          (\i. beal_cone_fam_coeff t (ixapp {i:num | i < n} w i)
                                     (ixapp {i:num | i < n} j i))`,
  REWRITE_TAC[beal_cone_fam_batch; beal_cone_fam_tpi; beal_cone_fam_coeff;
              beal_cone_fam_comap]);;

(* Over a field the polynomial 1 is not 0                                    *)
let BEAL_GAUSS_TENSOR_TRIALS_POLY_1_NE = prove
 (`!ka:A ring. field ka ==> ~(poly_1 ka:(V->num)->A = poly_0 ka)`,
  SIMP_TAC[field; poly_1; poly_0; POLY_CONST_EQ]);;

(* The view listen: its carrier, separation, and its encoding into its       *)
(* space                                                                     *)
let BEAL_GAUSS_TENSOR_TRIALS_LISTEN_ENCODE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r.
        beal_gauss_trial ka nu X tt /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> rh_view_carrier (beal_gauss_trial_listen tt R r) = X /\
            rh_view_separates (beal_gauss_trial_listen tt R r) /\
            !x. x IN X
                ==> rh_view_encode (beal_gauss_trial_listen tt R r) x IN
                    rh_view_space (beal_gauss_trial_listen tt R r)`,
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_LISTEN; BEAL_GAUSS_TRIAL_LISTEN_SEP;
    BEAL_CONE_TAP_ENCODE]);;

let BEAL_GAUSS_TRIAL_TAPE_NE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r.
        field ka /\ beal_gauss_trial ka nu X tt /\
        FINITE X /\ ~(X = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X
        ==> ?j. j IN beal_cone_fam_idx (beal_gauss_trial_tape ka nu tt R r) /\
                ~(beal_cone_fam_total (poly_ring ka nu) X
                    (beal_gauss_trial_tape ka nu tt R r) j = poly_0 ka)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_GEARS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x:idx` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TENSOR_TRIALS_LISTEN_ENCODE) THEN
  ASM_SMT_TAC[BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX; TR_BASIC_IXPAIR_IN_IXPROD;
    beal_gauss_trial_tape; BEAL_CONE_FAM_TOTAL_VIEW_TMUL_ENCODE;
    BEAL_GAUSS_TRIAL_GEARS; BEAL_GAUSS_TENSOR_TRIALS_POLY_1_NE]);;

let BEAL_GAUSS_TRIAL_BATCH_TAPE_NE = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r (n:num) s.
        field ka /\ beal_gauss_trial ka nu X tt /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\ ~(s = {})
        ==> ?j. j IN beal_cone_fam_idx
                       (beal_gauss_trial_batch_tape ka nu tt R r n) /\
                ~(beal_cone_fam_total (poly_ring ka nu) s
                    (beal_gauss_trial_batch_tape ka nu tt R r n) j =
                  poly_0 ka)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_GEARS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `kk:idx` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `w:idx` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TENSOR_TRIALS_LISTEN_ENCODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:num. i < n ==> ixapp {i:num | i < n} w i IN X`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_BASIC_IXAPP_IN_IXPI THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ixfun {i:num | i < n}
      (\i. ixpair (rh_view_encode (beal_gauss_trial_listen (tt:beal_gtrial) R r)
                     (ixapp {i:num | i < n} w i)) (kk:idx))` THEN
  ASM_SIMP_TAC[beal_gauss_trial_batch_tape; BEAL_GAUSS_TENSOR_TRIALS_BATCH_IDX;
    BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_trial_tape] THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (nu:idx->bool)`; `X:idx->bool`;
    `beal_gauss_trial_listen (tt:beal_gtrial) R r`;
    `beal_gauss_trial_gears (ka:A ring) nu tt`; `n:num`; `s:idx->bool`;
    `w:idx`; `\i:num. (kk:idx)`]
   BEAL_CONE_FAM_TOTAL_BATCH_ENCODE) THEN
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_GEARS; RING_PRODUCT_EQ_1; POLY_RING_CLAUSES;
    BEAL_GAUSS_TENSOR_TRIALS_POLY_1_NE]);;

let BEAL_GAUSS_TRIAL_TAPE_COEFF_INT = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r x j.
        field ka /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        x IN X /\ j IN beal_cone_fam_idx (beal_gauss_trial_tape ka nu tt R r)
        ==> beal_cone_fam_coeff (beal_gauss_trial_tape ka nu tt R r) x j IN
            beal_gauss_int_poly ka nu`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  FIRST_ASSUM(ASSUME_TAC o ISPEC `nu:idx->bool` o
    MATCH_MP BEAL_GAUSS_INT_POLY_SUBRING) THEN
  SUBGOAL_THEN
   `ixsnd j IN ixpi (beal_gauss_trial_s (tt:beal_gtrial))
                    (beal_gauss_trial_idx tt)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX; beal_gauss_trial_tape;
     beal_cone_fam_idx; beal_cone_fam_tmul; beal_cone_fam_lay;
     TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_GAUSS_TENSOR_TRIALS_TAPE_COEFF; IN_SUBRING_MUL; IN_SUBRING_1;
    IN_SUBRING_0; BEAL_GAUSS_TENSOR_TRIALS_GEARS_COEFF; IN_SUBRING_PRODUCT;
    BEAL_GAUSS_TRIAL_INTEGRAL; TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_GAUSS_TRIAL_TAPE_INT = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r j.
        field ka /\ beal_gauss_trial ka nu X tt /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        j IN beal_cone_fam_idx (beal_gauss_trial_tape ka nu tt R r)
        ==> beal_cone_fam_total (poly_ring ka nu) X
              (beal_gauss_trial_tape ka nu tt R r) j IN
            beal_gauss_int_poly ka nu`,
  ASM_SMT_TAC[beal_cone_fam_total; IN_SUBRING_SUM; BEAL_GAUSS_INT_POLY_SUBRING;
    BEAL_GAUSS_TRIAL_TAPE_COEFF_INT]);;

let BEAL_GAUSS_TRIAL_BATCH_TAPE_INT = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r (n:num) s j.
        field ka /\ beal_gauss_trial ka nu X tt /\ FINITE X /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\
        j IN beal_cone_fam_idx (beal_gauss_trial_batch_tape ka nu tt R r n)
        ==> beal_cone_fam_total (poly_ring ka nu) s
              (beal_gauss_trial_batch_tape ka nu tt R r n) j IN
            beal_gauss_int_poly ka nu`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_fam_total; beal_gauss_trial_batch_tape;
              BEAL_GAUSS_TENSOR_TRIALS_BATCH_COEFF] THEN
  ASM_SMT_TAC[IN_SUBRING_SUM; BEAL_GAUSS_INT_POLY_SUBRING; IN_SUBRING_PRODUCT;
    BEAL_GAUSS_TRIAL_TAPE_COEFF_INT; TR_TENSOR_PRICE_POWER_IXPOW_APP;
    beal_gauss_trial_batch_tape; BEAL_GAUSS_TENSOR_TRIALS_BATCH_IDX]);;

(* ------------------------------------------------------------------------- *)
(* Generating families of the body of a trial over an arena and a price.     *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_TRIAL_GEARS_GEN = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w.
        FINITE nu /\ beal_gauss_trial ka nu X tt /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body_gen p X
              (beal_cone_body_sum p X (beal_gauss_trial_s tt)
                 (\s. beal_cone_leg_at_site p X
                        (beal_gauss_trial_leg ka nu tt a p w s)
                        (beal_gauss_trial_site tt s)))
              (beal_cone_fam_map_coeff (beal_gauss_trial_gears ka nu tt)
                 (beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  MATCH_MP_TAC BEAL_CONE_BODY_GENS_CONGR THEN
  EXISTS_TAC
   `beal_cone_fam_tpi (beal_cone_pm_ring (p:beal_pmb))
      (beal_gauss_trial_s (tt:beal_gtrial))
      (\s. beal_cone_fam_atom (beal_gauss_trial_site tt s)
             (beal_gauss_trial_idx tt s)
             (\i x. beal_gauss_arena_eval (ka:A ring) (beal_cone_pm_ring p) nu
                      a w (beal_gauss_trial_coeff tt s i x)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_GEN_SUM; BEAL_GAUSS_TRIAL_LEG;
     BEAL_CONE_LEG_AT_SITE; BEAL_CONE_LEG_GEN_AT_SITE; BEAL_GAUSS_TRIAL_FIN_IDX;
     BEAL_GAUSS_TRIAL_GEN_LEG];
    REWRITE_TAC[beal_cone_fam_map_coeff; beal_cone_fam_lay;
                beal_gauss_trial_gears; beal_cone_fam_tpi; beal_cone_fam_atom];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `i IN ixpi (beal_gauss_trial_s (tt:beal_gtrial)) (beal_gauss_trial_idx tt)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      MATCH_MP BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX) THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `i:idx` o concl)) THEN
    REWRITE_TAC[beal_cone_fam_idx; beal_gauss_trial_gears; beal_cone_fam_tpi;
                beal_cone_fam_atom; beal_cone_fam_lay];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cone_fam_map_coeff; beal_cone_fam_coeff;
              beal_gauss_trial_gears; beal_cone_fam_tpi; beal_cone_fam_atom] THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (nu:idx->bool)`; `beal_cone_pm_ring (p:beal_pmb)`;
    `beal_gauss_arena_eval (ka:A ring) (beal_cone_pm_ring (p:beal_pmb))
                           (nu:idx->bool) a w`]
   (INST_TYPE [`:idx`,`:K`] RING_HOMOMORPHISM_PRODUCT)) THEN
  ASM_SMT_TAC[BEAL_GAUSS_ARENA_EVAL; o_DEF; BEAL_GAUSS_TRIAL_COEFF;
    TR_BASIC_IXAPP_IN_IXPI]);;

let BEAL_GAUSS_TRIAL_TAPE_GEN = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r a (p:beal_pmb) w.
        FINITE nu /\ FINITE X /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body_gen p X
              (beal_cone_body_backed p X
                 (beal_gauss_trial_body ka nu tt a p w) R r)
              (beal_cone_fam_tmul (beal_cone_pm_ring p)
                 (beal_cone_fam_view (beal_cone_pm_ring p)
                    (beal_gauss_trial_listen tt R r))
                 (beal_cone_fam_map_coeff (beal_gauss_trial_gears ka nu tt)
                    (beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_TAP) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TENSOR_TRIALS_SUM_BODY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[beal_cone_body_backed; beal_gauss_trial_body] THEN
  MP_TAC(ISPECL
   [`p:beal_pmb`; `X:idx->bool`;
    `beal_cone_body_view (p:beal_pmb) X
                         (beal_gauss_trial_tap (tt:beal_gtrial))`;
    `beal_cone_body_sum (p:beal_pmb) X (beal_gauss_trial_s tt)
       (\s. beal_cone_leg_at_site p X
              (beal_gauss_trial_leg (ka:A ring) nu tt a p w s)
              (beal_gauss_trial_site tt s))`;
    `beal_cone_body_view (p:beal_pmb) X (beal_cone_rows_backs R r)`]
   BEAL_CONE_SEPARATION_ADD_RCOMM) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_VIEW; BEAL_CONE_ROWS_BACKS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_BODY_VIEW_SUP; BEAL_CONE_ROWS_BACKS;
    GSYM beal_gauss_trial_listen; BEAL_CONE_BODY_GEN_ADD; BEAL_CONE_BODY_VIEW_GEN;
    BEAL_CONE_BODY_VIEW; BEAL_GAUSS_TRIAL_LISTEN; BEAL_GAUSS_TRIAL_GEARS_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary prices of the backed body and of its batches (the theorems   *)
(* that use a cost law).                                                     *)
(* ------------------------------------------------------------------------- *)

(* The layout of the tape with its coefficients mapped *)
let BEAL_GAUSS_TENSOR_TRIALS_TAPE_MAP_LAY = prove
 (`!(ka:A ring) nu (tt:beal_gtrial) R r (kb:B ring) f.
        beal_cone_fam_lay
          (beal_cone_fam_tmul kb
             (beal_cone_fam_view kb (beal_gauss_trial_listen tt R r))
             (beal_cone_fam_map_coeff (beal_gauss_trial_gears ka nu tt) f)) =
        beal_cone_fam_lay (beal_gauss_trial_tape ka nu tt R r)`,
  REWRITE_TAC[beal_gauss_trial_tape; beal_cone_fam_tmul; beal_cone_fam_lay;
              beal_cone_fam_view; beal_cone_fam_basis;
              beal_cone_fam_map_coeff]);;

let BEAL_GAUSS_TRIAL_TAPE_ORD = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r a (p:beal_pmb) w.
        FINITE nu /\ FINITE X /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a
        ==> beal_cone_body_ord p X
              (beal_cone_body_backed p X
                 (beal_gauss_trial_body ka nu tt a p w) R r) =
            beal_gauss_poly ka nu a p
              (beal_cone_fam_lay (beal_gauss_trial_tape ka nu tt R r))
              (beal_cone_fam_total (poly_ring ka nu) X
                 (beal_gauss_trial_tape ka nu tt R r)) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_TAPE_GEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] BEAL_CONE_COSTS_ORD_EQ)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_BACKED; BEAL_GAUSS_TRIAL_BODY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_gauss_poly; rh_flex_price_real;
              BEAL_GAUSS_TENSOR_TRIALS_TAPE_MAP_LAY] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (p:beal_pmb)`; `beal_cone_pm_av (p:beal_pmb)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
                  RH_PRICE_FLEX_PRICE];
    REWRITE_TAC[beal_gauss_arena_eval; POLY_EXTEND];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_cone_fam_idx; beal_cone_fam_lay;
    BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX; beal_gauss_trial_tape;
    BEAL_CONE_FAM_TOTAL_VIEW_TMUL_MAP; BEAL_GAUSS_ARENA_EVAL;
    BEAL_GAUSS_TRIAL_LISTEN; BEAL_GAUSS_TRIAL_GEARS]);;

let BEAL_GAUSS_TRIAL_BATCH_TAPE_ORD = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) R r a (p:beal_pmb) w (n:num) s.
        FINITE nu /\ FINITE X /\ beal_gauss_trial ka nu X tt /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        s SUBSET ixpow X n
        ==> beal_cone_body_ord p s
              (beal_cone_body_batch p X
                 (beal_cone_body_backed p X
                    (beal_gauss_trial_body ka nu tt a p w) R r) n s) =
            beal_gauss_poly ka nu a p
              (beal_cone_fam_lay (beal_gauss_trial_batch_tape ka nu tt R r n))
              (beal_cone_fam_total (poly_ring ka nu) s
                 (beal_gauss_trial_batch_tape ka nu tt R r n)) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_TRIAL_TAPE_GEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `s:idx->bool`] o MATCH_MP
   (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`]
     BEAL_CONE_BODY_GEN_BATCH)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_BACKED; BEAL_GAUSS_TRIAL_BODY] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] BEAL_CONE_COSTS_ORD_EQ)) THEN
  ASM_SIMP_TAC[BEAL_CONE_BODY_BATCH; BEAL_CONE_BODY_BACKED;
               BEAL_GAUSS_TRIAL_BODY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_gauss_poly; rh_flex_price_real; beal_gauss_trial_batch_tape;
              BEAL_GAUSS_TENSOR_TRIALS_BATCH_LAY;
              BEAL_GAUSS_TENSOR_TRIALS_TAPE_MAP_LAY] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (p:beal_pmb)`; `beal_cone_pm_av (p:beal_pmb)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price;
                  RH_PRICE_FLEX_PRICE];
    REWRITE_TAC[beal_gauss_arena_eval; POLY_EXTEND];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_POW; beal_cone_fam_idx; beal_cone_fam_lay;
    BEAL_GAUSS_TENSOR_TRIALS_TAPE_IDX; beal_gauss_trial_tape;
    BEAL_CONE_FAM_TOTAL_BATCH_MAP; BEAL_GAUSS_ARENA_EVAL; BEAL_GAUSS_TRIAL_LISTEN;
    BEAL_GAUSS_TRIAL_GEARS]);;

type_invention_error := false;;
