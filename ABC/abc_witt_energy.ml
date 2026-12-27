(* ========================================================================= *)
(* The energy bound: abc_witt_w_energy p s r w x says that slot j of the     *)
(* Witt vector x of polynomials has w-degree at most j p^j. It is preserved  *)
(* by addition, and in characteristic p by multiplication (pure-slot         *)
(* multiplication, paragraph 2 of the paper).                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_ops.ml: x IN abc_witt_w p s (poly_ring r      *)
(*   (:V)), ring statements under prime p /\ ~(p = 2).                       *)
(* - ABC_WITT_W_ENERGY_TRUNC and _OF_TRUNC give the energy bound by the      *)
(*   degrees of the truncations; the truncation to length j + 1 is           *)
(*   abc_witt_w_trunc (poly_ring r (:V)) (j + 1).                            *)
(* - Characteristic p is ring_char r = p for the coefficient ring r.         *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_ops.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
let ABC_WITT_W_ENERGY_TRUNC = prove
 (`!p s (r:A ring) (w:V->real) (x:num->(V->num)->A) j.
        abc_witt_w_energy p s r w x /\ j < s
        ==> abc_witt_w_deg p (j + 1) r w (&j)
              (abc_witt_w_trunc (poly_ring r (:V)) (j + 1) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_w_energy; abc_witt_w_deg] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[abc_witt_w_trunc] THEN
  MATCH_MP_TAC ABC_WITT_DEG_MONO THEN EXISTS_TAC `&i * &p pow i` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_OF_NUM_LE; REAL_POW_LE; REAL_POS] THEN ASM_ARITH_TAC]);;
let ABC_WITT_W_ENERGY_OF_TRUNC = prove
 (`!p s (r:A ring) (w:V->real) (x:num->(V->num)->A).
        (!j. j < s
             ==> abc_witt_w_deg p (j + 1) r w (&j)
                   (abc_witt_w_trunc (poly_ring r (:V)) (j + 1) x))
        ==> abc_witt_w_energy p s r w x`,
  ASM_SMT_TAC[abc_witt_w_energy; abc_witt_w_deg; abc_witt_w_trunc]);;
let ABC_WITT_W_ENERGY_ADD = prove
 (`!p s (r:A ring) (w:V->real) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_energy p s r w x /\ abc_witt_w_energy p s r w y
        ==> abc_witt_w_energy p s r w
              (ring_add (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_ENERGY_OF_TRUNC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `j + 1`; `poly_ring (r:A ring) (:V)`]
    ABC_WITT_W_TRUNC) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; ABC_WITT_W_DEG_ADD;
    RING_HOMOMORPHISM_IN_CARRIER; ABC_WITT_W_ENERGY_TRUNC]);;

let ABC_WITT_W_ENERGY_OF_DEG_ZERO = prove
 (`!p s (r:A ring) (w:V->real) (x:num->(V->num)->A).
        abc_witt_w_deg p s r w (&0) x ==> abc_witt_w_energy p s r w x`,
  ASM_SMT_TAC[abc_witt_w_energy; abc_witt_w_deg; ABC_WITT_DEG_MONO;
    REAL_LE_MUL; REAL_POW_LE]);;
let ABC_WITT_W_ENERGY_ZERO = prove
 (`!p s (r:A ring) (w:V->real).
        prime p /\ ~(p = 2)
        ==> abc_witt_w_energy p s r w
              (ring_0(abc_witt_w p s (poly_ring r (:V))))`,
  ASM_SMT_TAC[ABC_WITT_W_ENERGY_OF_DEG_ZERO; ABC_WITT_W_DEG_ZERO]);;
let ABC_WITT_W_ENERGY_MAP_C = prove
 (`!p s (r:A ring) (w:V->real) (x:num->A).
        abc_witt_w_energy p s r w ((poly_const r:A->(V->num)->A) o x)`,
  ASM_SMT_TAC[ABC_WITT_W_ENERGY_OF_DEG_ZERO; ABC_WITT_W_DEG_MAP_C]);;
let ABC_WITT_W_ENERGY_ONE = prove
 (`!p s (r:A ring) (w:V->real).
        prime p /\ ~(p = 2)
        ==> abc_witt_w_energy p s r w
              (ring_1(abc_witt_w p s (poly_ring r (:V))))`,
  ASM_SMT_TAC[ABC_WITT_W_ENERGY_OF_DEG_ZERO; ABC_WITT_W_DEG_ONE]);;
let ABC_WITT_W_ENERGY_SUM = prove
 (`!p s (r:A ring) (w:V->real) (t:K->bool) z.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t
             ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
                 abc_witt_w_energy p s r w (z i))
        ==> abc_witt_w_energy p s r w
              (ring_sum (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_ENERGY_ZERO; ABC_WITT_W_ENERGY_ADD]);;
let ABC_WITT_W_ENERGY_SINGLE = prove
 (`!p s (r:A ring) (w:V->real) i f.
        abc_witt_deg r w (&i * &p pow i) f
        ==> abc_witt_w_energy p s r w
              (abc_witt_w_single (poly_ring r (:V)) s i f)`,
  ASM_SMT_TAC[abc_witt_w_energy; abc_witt_w_single; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ZERO]);;
let ABC_WITT_W_MUL_SUM_SINGLE = prove
 (`!p s (r:A ring) x y.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s r) /\
        y IN ring_carrier(abc_witt_w p s r)
        ==> ring_mul (abc_witt_w p s r) x y =
            ring_sum (abc_witt_w p s r) {m | m < s}
              (\m. ring_sum (abc_witt_w p s r) {n | n < s}
                     (\n. abc_witt_w_single r s (m + n)
                            (ring_mul r (ring_pow r (x m) (p EXP n))
                                        (ring_pow r (y n) (p EXP m)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_SUM_SINGLE) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `y:num->A`]
    ABC_WITT_W_SUM_SINGLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun thy -> DISCH_THEN(fun thx ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM thy] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM thx])) THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`;
                 `\j. abc_witt_w_single (r:A ring) s j ((x:num->A) j)`;
                 `ring_sum (abc_witt_w p s (r:A ring)) {n | n < s}
                    (\j. abc_witt_w_single r s j ((y:num->A) j))`;
                 `{m:num | m < s}`] RING_SUM_RMUL) THEN
  ASM_SIMP_TAC[RING_SUM; FINITE_NUMSEG_LT; ABC_WITT_W_SINGLE_IN_CARRIER;
    ABC_WITT_W_SLOT_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT;
    ABC_WITT_W_SINGLE_IN_CARRIER; ABC_WITT_W_SLOT_IN_CARRIER] THEN
  ASM_SMT_TAC[RING_SUM_EQ; ABC_WITT_W_SINGLE_MUL_SINGLE;
    ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_WITT_W_ENERGY_MUL = prove
 (`!p s (r:A ring) (w:V->real) x y.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_energy p s r w x /\ abc_witt_w_energy p s r w y
        ==> abc_witt_w_energy p s r w
              (ring_mul (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_W_MUL_SUM_SINGLE; RING_CHAR_POLY_RING] THEN
  MATCH_MP_TAC ABC_WITT_W_ENERGY_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_W_ENERGY_SUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_WITT_W_SINGLE_IN_CARRIER THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_W_ENERGY_SINGLE THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `&(m + n) * &p pow (m + n) =
    &(p EXP n) * (&m * &p pow m) + &(p EXP m) * (&n * &p pow n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD; REAL_POW_ADD] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; ABC_WITT_DEG_MUL; RING_POLYNOMIAL_POW;
    abc_witt_w_energy; ABC_WITT_DEG_POW; ABC_WITT_W_SLOT_IN_CARRIER]);;
let ABC_WITT_W_ENERGY_PROD = prove
 (`!p s (r:A ring) (w:V->real) (t:K->bool) z.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ FINITE t /\
        (!i. i IN t
             ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
                 abc_witt_w_energy p s r w (z i))
        ==> abc_witt_w_energy p s r w
              (ring_product (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_ENERGY_ONE; ABC_WITT_W_ENERGY_MUL]);;
let ABC_WITT_W_ENERGY_POW = prove
 (`!p s (r:A ring) (w:V->real) x n.
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_energy p s r w x
        ==> abc_witt_w_energy p s r w
              (ring_pow (abc_witt_w p s (poly_ring r (:V))) x n)`,
  REPLICATE_TAC 5 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; ABC_WITT_W_ENERGY_ONE];
    ASM_SMT_TAC[ring_pow; ABC_WITT_W_ENERGY_MUL; RING_POW]]);;
