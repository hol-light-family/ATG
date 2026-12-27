(* ========================================================================= *)
(* Weight budgets for the formal expansion. The degree budget of the         *)
(* auxiliary polynomial f gives bounds for the residual with the expected    *)
(* savings: a cheaper cost x for the first Witt variable saves (y - x)       *)
(* times the lower bound d of f in that variable                             *)
(* (ABC_RESIDUAL_DEG_CHEAPER), the formal expansion keeps the scaled         *)
(* degree bound when the factors cost at most x in total                     *)
(* (ABC_RESIDUAL_DEG_FORMAL) and the energy bound                            *)
(* (ABC_RESIDUAL_DEG_FORMAL_ENERGY, characteristic p), hence the bounds      *)
(* for the residual (ABC_RESIDUAL_DEG_RESIDUAL_CHEAPER,                      *)
(* ABC_RESIDUAL_DEG_RESIDUAL_ENERGY).                                        *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_residual_formal.ml and                   *)
(* ABC/abc_count_statement.ml).                                              *)
(* - f is typed: f IN ring_carrier(poly_ring r (abc_count_slot s))           *)
(*   (ABC_RESIDUAL_DEG_CHEAPER needs only ring_polynomial r f). The upper    *)
(*   and lower bounds are abc_witt_deg r and abc_witt_low r; the weights     *)
(*   are abc_witt_wt p, abc_count_x_wt p (the first Witt variable),          *)
(*   abc_witt_energy p, and abc_witt_scaled_wt p (abc_count_vec2 x y) with   *)
(*   the costs x and y of the two Witt variables; on the variables of the    *)
(*   expansion the costs are abc_residual_var_assign g c y.                  *)
(* - The sums are over the FINITE index set t; the cost of the factors is    *)
(*   sum t (\i. &(e i) * g i).                                               *)
(* - The prime p is odd: prime p /\ ~(p = 2) (the convention of the Witt     *)
(*   ring, ABC/abc_witt_vec.ml); ~(s = 0) and, for characteristic p,         *)
(*   ring_char r = p are hypotheses where they are needed; the truncation    *)
(*   weight is rho.                                                          *)
(* - Proofs: the lemma ABC_RESIDUAL_COUNT_SLOT_LEMMA (the inclusion of       *)
(*   poly_ring r (abc_count_slot s) into abc_witt_wp r s);                   *)
(*   POLY_RING_IMP_POLYNOMIAL of Library/ringtheory.ml.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_statement.ml";;
needs "ABC/abc_residual_cut_cost.ml";;
needs "ABC/abc_residual_formal.ml";;
needs "ABC/abc_witt_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The weight budget from a cheaper coordinate.                              *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_DEG_CHEAPER = prove
 (`!p (r:A ring) (f:(num#num->num)->A) D x y d.
        ring_polynomial r f /\ &0 <= y /\ x <= y /\
        abc_witt_deg r (abc_witt_wt p) D f /\
        abc_witt_low r (abc_count_x_wt p) d f
        ==> abc_witt_deg r (abc_witt_scaled_wt p (abc_count_vec2 x y))
              (y * D - (y - x) * d) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_witt_scaled_wt p (abc_count_vec2 x y) =
    (\v:num#num. y * abc_witt_wt p v - (y - x) * abc_count_x_wt p v)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abc_witt_scaled_wt; abc_count_vec2;
     abc_count_x_wt];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_DEG_SUB_WEIGHT; ABC_WITT_DEG_SCALED; ETA_AX;
    ABC_WITT_LOW_SCALED; REAL_SUB_LE]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the formal expansion.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_COUNT_SLOT_LEMMA = prove
 (`!(r:A ring) s f.
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> f IN ring_carrier(abc_witt_wp r s)`,
  REWRITE_TAC[abc_witt_wp; abc_count_slot; POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let ABC_RESIDUAL_DEG_FORMAL = prove
 (`!p s (r:A ring) (t:I->bool) e f D (g:I->real) x y.
        prime p /\ ~(p = 2) /\ FINITE t /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_scaled_wt p (abc_count_vec2 x y)) D f /\
        sum t (\i. &(e i) * g i) <= x
        ==> abc_witt_deg r
              (abc_witt_scaled_wt p (abc_residual_var_assign g x y)) D
              (abc_residual_formal p s r t e f)`,
  let wx v =
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_residual_var_assign
      (g:I->real) x y`; v]
             ABC_WITT_W_DEG_WX_SCALED) THEN
    REWRITE_TAC[abc_residual_var_assign] in
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_residual_formal] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
    [GSYM I_O_ID] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_SCALED THEN MAP_EVERY EXISTS_TAC [`p:num`;
    `s:num`; `abc_count_vec2 (x:real) y`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_RESIDUAL_COUNT_SLOT_LEMMA] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[abc_count_vec2] THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; RING_ADD; RING_PRODUCT];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[abc_count_vec2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      wx `abc_residual_var_other:(I)abc_residual_var`] THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_ADD THEN
    ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; RING_PRODUCT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_WITT_W_DEG_MONO THEN
      EXISTS_TAC `sum t (\i. &((e:I->num) i) * (g:I->real) i)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_WITT_W_DEG_PROD THEN
      ASM_SIMP_TAC[RING_POW; ABC_WITT_WX_IN_CARRIER] THEN
      X_GEN_TAC `k:I` THEN DISCH_TAC THEN
      MATCH_MP_TAC ABC_WITT_W_DEG_POW THEN
      ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER] THEN
      wx `abc_residual_var_factor (k:I)`;
      wx `abc_residual_var_inc:(I)abc_residual_var`]]);;

let ABC_RESIDUAL_DEG_FORMAL_ENERGY = prove
 (`!p s (r:A ring) (t:I->bool) e f D.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ FINITE t /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_energy p) D f
        ==> abc_witt_deg r (abc_witt_energy p) D
              (abc_residual_formal p s r t e f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_residual_formal] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
    [GSYM I_O_ID] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_ENERGY THEN MAP_EVERY EXISTS_TAC [`p:num`;
    `s:num`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_RESIDUAL_COUNT_SLOT_LEMMA] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[abc_count_vec2] THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; RING_ADD; RING_PRODUCT];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[abc_count_vec2] THEN
    ASM_SMT_TAC[ABC_WITT_W_ENERGY_WX; ABC_WITT_W_ENERGY_ADD;
      ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_ENERGY_PROD; RING_POW; RING_PRODUCT;
      ABC_WITT_W_ENERGY_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the residual.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_DEG_RESIDUAL_CHEAPER = prove
 (`!p s (r:A ring) (t:I->bool) e f D (g:I->real) x y d c rho b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE t /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        &0 <= y /\ x <= y /\ x <= c /\
        abc_witt_deg r (abc_witt_wt p) D f /\
        abc_witt_low r (abc_count_x_wt p) d f /\
        sum t (\i. &(e i) * g i) <= x
        ==> abc_witt_deg r
              (abc_witt_scaled_wt p (abc_residual_var_assign g c y))
              (y * D - (y - x) * d + (c - x) * rho - sum t (\i. &(b i) * g i))
              (abc_residual_residual p s r t rho e b f)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_RESIDUAL_DEG_RESIDUAL_SCALED THEN
  ASM_SMT_TAC[ABC_RESIDUAL_DEG_FORMAL; ABC_RESIDUAL_DEG_CHEAPER;
    POLY_RING_IMP_POLYNOMIAL]);;

let ABC_RESIDUAL_DEG_RESIDUAL_ENERGY = prove
 (`!p s (r:A ring) (t:I->bool) e f D rho b.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ ring_char r = p /\ FINITE t /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_energy p) D f
        ==> abc_witt_deg r (abc_witt_energy p) D
              (abc_residual_residual p s r t rho e b f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `t:I->bool`; `e:I->num`;
                 `f:(num#num->num)->A`;
                 `abc_witt_energy p:(I)abc_residual_var#num->real`;
                 `D:real`; `rho:real`; `b:I->num`]
                ABC_RESIDUAL_DEG_RESIDUAL) THEN
  ASM_SIMP_TAC[ABC_RESIDUAL_DEG_FORMAL_ENERGY; POLY_RING_IMP_POLYNOMIAL;
    abc_witt_energy; abc_residual_var_base; REAL_MUL_LZERO; REAL_MUL_RZERO;
    SUM_0; REAL_SUB_RZERO]);;
