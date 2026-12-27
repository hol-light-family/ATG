(* ========================================================================= *)
(* Weight and energy bounds for the linear coordinate changes                *)
(* abc_count_pull p s r c: a weight bound (ABC_COUNT_DEG_PULL), exact        *)
(* homogeneity (ABC_COUNT_HOMOG_PULL) and, in characteristic p, an energy    *)
(* bound (ABC_COUNT_ENERGY_PULL) pass to the pullback, since each coordinate *)
(* of the change is slotwise homogeneous of weight 1                         *)
(* (ABC_COUNT_SLOTWISE_PULL).                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_count_pull.ml and ABC/abc_witt_bounds.ml: a bound  *)
(*   and exact homogeneity for a weight are abc_witt_deg and abc_witt_homog  *)
(*   with the ring explicit, the weight and the energy are abc_witt_wt p and *)
(*   abc_witt_energy p, slotwise homogeneity is abc_witt_w_homog; the        *)
(*   entries of the matrix c are Witt vectors and f is in the slot ring      *)
(*   poly_ring r (abc_count_slot s).                                         *)
(* - Characteristic p is ring_char r = p.                                    *)
(* - As everywhere with the Witt ring (ABC/abc_witt_vec.ml): ~(p = 2).       *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_pull.ml";;
needs "ABC/abc_witt_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Each coordinate of the change is slotwise homogeneous of weight one.      *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_SLOTWISE_PULL = prove
 (`!p s (r:A ring) c i.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        i < 2
        ==> abc_witt_w_homog p s r (abc_witt_wt p) (&1)
              (rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                 {j | j < 2} {j | j < 2}
                 (rmatrix_map (\y:num->A. poly_const r o y)
                              {j | j < 2} {j | j < 2} c)
                 (abc_witt_wx r s) i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  MATCH_MP_TAC ABC_WITT_W_HOMOG_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MAP_COMPONENT; IN_ELIM_THM; RING_MUL;
    ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W2] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `&1 = &0 + &1`] THEN
  ASM_SIMP_TAC[ABC_WITT_W_HOMOG_MUL; ABC_WITT_W_HOMOG_MAP_C;
    ABC_WITT_W_HOMOG_WX; ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W2]);;

(* ------------------------------------------------------------------------- *)
(* Total coordinates of a pullback (internal lemmas).                        *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_PB_ALT = prove
 (`!p s (r:A ring) c f.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s))
        ==> abc_count_pull p s r c f =
            abc_witt_waeval (r,poly_ring r (:num#num)) (poly_const r o I)
              (\i. if i < 2
                   then rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                          {j | j < 2} {j | j < 2}
                          (rmatrix_map (\y:num->A. poly_const r o y)
                                       {j | j < 2} {j | j < 2} c)
                          (abc_witt_wx r s) i
                   else rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                          {j | j < 2} {j | j < 2}
                          (rmatrix_map (\y:num->A. poly_const r o y)
                                       {j | j < 2} {j | j < 2} c)
                          (abc_witt_wx r s) 0) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ABC_COUNT_PULL_ALT; I_O_ID] THEN
  MATCH_MP_TAC ABC_COUNT_PULL_SLOT_EQ THEN EXISTS_TAC `s:num` THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `abc_count_slot s` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[ABC_COUNT_PULL_VEC_W]);;

let ABC_COUNT_PB_CARRIER = prove
 (`!p s (r:A ring) c i j.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r))
        ==> (if i < 2
             then rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                    {j | j < 2} {j | j < 2}
                    (rmatrix_map (\y:num->A. poly_const r o y)
                                 {j | j < 2} {j | j < 2} c)
                    (abc_witt_wx r s) i
             else rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                    {j | j < 2} {j | j < 2}
                    (rmatrix_map (\y:num->A. poly_const r o y)
                                 {j | j < 2} {j | j < 2} c)
                    (abc_witt_wx r s) 0) j IN
            ring_carrier(poly_ring r (:num#num))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_RING_MONO THEN
  EXISTS_TAC `abc_count_slot s` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ABC_COUNT_PULL_VEC_W; ARITH_RULE `0 < 2`]);;

let ABC_COUNT_PB_ENERGY = prove
 (`!p s (r:A ring) c i.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        i < 2
        ==> abc_witt_w_energy p s r (abc_witt_energy p)
              (rmatrix_apply (abc_witt_w p s (poly_ring r (:num#num)))
                 {j | j < 2} {j | j < 2}
                 (rmatrix_map (\y:num->A. poly_const r o y)
                              {j | j < 2} {j | j < 2} c)
                 (abc_witt_wx r s) i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM] THEN
  MATCH_MP_TAC ABC_WITT_W_ENERGY_SUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RMATRIX_MAP_COMPONENT;
    ABC_COUNT_PULL_CONST_W; ABC_COUNT_PULL_WX_W2; RING_MUL;
    ABC_WITT_W_ENERGY_MUL; ABC_WITT_W_ENERGY_MAP_C; ABC_WITT_W_ENERGY_WX]);;

(* ------------------------------------------------------------------------- *)
(* Degree, homogeneity and energy of a pullback.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_COUNT_DEG_PULL = prove
 (`!p s (r:A ring) c d f.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) d (abc_count_pull p s r c f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_PB_ALT] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_WT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_COUNT_PB_CARRIER] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET]; ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC ABC_WITT_W_HOMOG_DEG THEN
  COND_CASES_TAC THEN MATCH_MP_TAC ABC_COUNT_SLOTWISE_PULL THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let ABC_COUNT_HOMOG_PULL = prove
 (`!p s (r:A ring) c d f.
        prime p /\ ~(p = 2) /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_homog r (abc_witt_wt p) d f
        ==> abc_witt_homog r (abc_witt_wt p) d (abc_count_pull p s r c f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_PB_ALT] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_WAEVAL_WT THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_COUNT_PB_CARRIER] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET]; ALL_TAC] THEN
  GEN_TAC THEN
  COND_CASES_TAC THEN MATCH_MP_TAC ABC_COUNT_SLOTWISE_PULL THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let ABC_COUNT_ENERGY_PULL = prove
 (`!p s (r:A ring) c d f.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        (!a b. a < 2 /\ b < 2 ==> c a b IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(poly_ring r (abc_count_slot s)) /\
        abc_witt_deg r (abc_witt_energy p) d f
        ==> abc_witt_deg r (abc_witt_energy p) d (abc_count_pull p s r c f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COUNT_PB_ALT] THEN
  MATCH_MP_TAC ABC_WITT_DEG_WAEVAL_ENERGY THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; ABC_COUNT_PB_CARRIER] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ABC_COUNT_SLOT_WP; SUBSET]; ALL_TAC] THEN
  GEN_TAC THEN
  COND_CASES_TAC THEN MATCH_MP_TAC ABC_COUNT_PB_ENERGY THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;
