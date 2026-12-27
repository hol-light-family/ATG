(* ========================================================================= *)
(* Integer polynomials in j and its q-stretches, over any field.             *)
(*                                                                           *)
(* laurent_zpoly2 k c m x y: Phi(x,y) in k((q)) for Phi in Z[X][Y] with      *)
(* integer coefficients c a b (a outer, b inner) up to m.                    *)
(*                                                                           *)
(* Statement: MODULAR_JQ_PHI_QEXPAND: if Phi(j, j(q^n)) = 0 over Q then      *)
(* Phi(j(q^d), j(q^(dn))) = 0 over any field k.                              *)
(* The local lemmas QP5x_* and QP6x_* stay with their user. The file         *)
(* needs FLT/modcurve_x1.ml.                                                 *)
(*                                                                           *)
(* Statement:                                                                *)
(* MODULAR_POLYNOMIAL_DATA_CX_COEFF:                                         *)
(* integer coefficients c a b, zero outside a, b <= m, monic of degree       *)
(* dedekind_psi N in the outer variable, with Phi(j, j(q^N)) = 0 over Q are  *)
(* the coefficients of modular_polynomial N (by the q-expansion of j on the  *)
(* upper half plane and MODULAR_POLYNOMIAL_MINIMAL). It also needs           *)
(* FLT/modcurve_jqsum.ml and FLT/mf_modpolysym.ml.                           *)
(*                                                                           *)
(* Statement:                                                                *)
(* MODULAR_POLYNOMIAL_DATA_NONEMPTY: for N > 0 the integer                   *)
(* coefficients of modular_polynomial N with m = N * dedekind_psi N are      *)
(* modular polynomial data (MODULAR_POLYNOMIAL_DATA_COMPLEX_ID gives Phi(j,  *)
(* j(q^N)) = 0 over C by the q-expansion of j and MODULAR_POLYNOMIAL_ROOT,   *)
(* and MODULAR_POLYNOMIAL_DATA_RATIONAL_OF_COMPLEX brings it down to Q).     *)
(*                                                                           *)
(* Statement:                                                                *)
(* MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT: for 2 <= N not a square, the   *)
(* diagonal Phi(x,x) of modular polynomial data has leading coefficient 1 or *)
(* -1. By the lemma MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_MP_DIAG: *)
(* at z = i n the product over hnf_prim N of j(z) - j(Mz), each factor times *)
(* its larger q, tends to +/-1, while Phi_N(j,j) q^D tends to the leading    *)
(* coefficient, so the norms force norm 1 (QEXPANSION_LIMIT, LIM_CPRODUCT,   *)
(* NORM_CPRODUCT; no new constants).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 69 theorems of this file are kept.  *)

needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_jqsum.ml";;
needs "FLT/mf_modpolysym.ml";;

(* ------------------------------------------------------------------------- *)
(* The integer polynomial Phi(x,y) in k((q)).                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ZPOLY2 = new_definition
`laurent_zpoly2 (k:A ring) (c:num->num->int) m x y =
    ring_sum (laurent_field k) (0..m)
     (\a. ring_mul (laurent_field k)
           (ring_sum (laurent_field k) (0..m)
             (\b. ring_mul (laurent_field k)
                   (laurent_const k (ring_of_int k (c a b)))
                   (ring_pow (laurent_field k) x b)))
           (ring_pow (laurent_field k) y a))`;;

let LAURENT_ZPOLY2_IN_CARRIER = prove
 (`!(k:A ring) c m x y.
        laurent_zpoly2 k c m x y IN ring_carrier(laurent_field k)`,
  REWRITE_TAC[LAURENT_ZPOLY2; RING_SUM]);;

let MODULAR_JQ_CARRIER = prove
 (`!k:A ring. field k ==> modular_jq k IN ring_carrier(laurent_field k)`,
  SIMP_TAC[MODULAR_JQ]);;

let LAURENT_QEXPAND_CARRIER = prove
 (`!(k:A ring) n z.
        field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k n z IN ring_carrier(laurent_field k)`,
  SIMP_TAC[LAURENT_QEXPAND]);;

(* ------------------------------------------------------------------------- *)
(* The q-stretch q -> q^n of k((q)) is a ring homomorphism.                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_MUL = prove
 (`!(k:A ring) n (x:((1->num)->A)#((1->num)->A)->bool) y.
        field k /\ ~(n = 0) /\
        x IN ring_carrier(laurent_field k) /\
        y IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k n (ring_mul (laurent_field k) x y) =
            ring_mul (laurent_field k) (laurent_qexpand k n x)
                                       (laurent_qexpand k n y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0:int < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. (!j. j < --(&N) ==> laurent_coeff k j x = ring_0 (k:A ring)) /\
        (!j. j < --(&N) ==> laurent_coeff k j y = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `b2:int` THEN DISCH_TAC THEN
    X_GEN_TAC `b1:int` THEN DISCH_TAC THEN
    EXISTS_TAC `num_of_int(abs b1 + abs b2)` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. &n * u < --(&(n * N)) ==> u < --(&N:int)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH `--(a * b):int = a * --b`;
      INT_LT_LMUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k n z IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z j. z IN ring_carrier(laurent_field k) /\
          (!j. j < --(&N) ==> laurent_coeff k j z = ring_0 k) /\
          j < --(&(n * N))
          ==> laurent_coeff k j (laurent_qexpand k n z) = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_QEXPAND];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`k:A ring`;
    `laurent_qexpand k n (x:((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand k n (y:((1->num)->A)#((1->num)->A)->bool)`;
    `n * N:num`; `i:int`] LAURENT_COEFF_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; RING_MUL] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
      `y:((1->num)->A)#((1->num)->A)->bool`; `N:num`; `q:int`]
      LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!u. (--(&(n * N)) <= &n * u /\ &n * u <= &n * q + &(n * N)) <=>
          (--(&N) <= u /\ u <= q + &N:int)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL; INT_ARITH `--(a * b):int = a * --b`;
        GSYM INT_ADD_LDISTRIB; INT_LE_LMUL_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g:int->A.
        (!j. ~(&n divides j) ==> g j = ring_0 k)
        ==> ring_sum k {j | --(&(n * N)) <= j /\ j <= &n * q + &(n * N)} g =
            ring_sum k {u | --(&N) <= u /\ u <= q + &N} (g o (\u. &n * u))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS `ring_sum k (IMAGE (\u. &n
        * u) {u | --(&N) <= u /\ u <= q + &N}) (g:int->A)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_SMT_TAC[int_divides];
        ASM_SMT_TAC[RING_SUM_IMAGE; INT_EQ_MUL_LCANCEL]];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    W(fun (asl,w) -> FIRST_X_ASSUM(MP_TAC o ISPEC (rand(lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MUL_LZERO; RING_0; LAURENT_COEFF_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; GSYM INT_SUB_LDISTRIB; MC_INT_DIV_LMUL;
      INTEGER_RULE `!d x:int. d divides d * x`];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `j:int` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `&n divides (j:int)` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~(&n divides (i - j:int))` (fun th -> REWRITE_TAC[th])
      THENL
       [ASM_SMT_TAC[INTEGER_RULE
         `!d i j:int. d divides j /\ d divides (i - j) ==> d divides i`];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER];
      ASM_SMT_TAC[RING_MUL_LZERO; RING_0; LAURENT_COEFF_IN_CARRIER]]]);;

let RING_HOMOMORPHISM_LAURENT_QEXPAND = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0)
        ==> ring_homomorphism(laurent_field k,laurent_field k)
                             (laurent_qexpand k n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND];
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; RING_0; LRF_COEFF_0; COND_ID];
    ASM_SMT_TAC[LAURENT_CONST_1; LAURENT_COEFF_EQ; LAURENT_QEXPAND;
      LAURENT_CONST; RING_1; MC_INT_DIV_LMUL; int_divides];
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SMT_TAC[LAURENT_QEXPAND; RING_NEG; LAURENT_COEFF_NEG; RING_NEG_0];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SMT_TAC[LAURENT_QEXPAND; RING_ADD; LAURENT_COEFF_ADD; RING_ADD_LZERO;
      RING_0];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_MUL]]);;

let LAURENT_QEXPAND_CONST = prove
 (`!(k:A ring) n c.
        field k /\ ~(n = 0) /\ c IN ring_carrier k
        ==> laurent_qexpand k n (laurent_const k c) = laurent_const k c`,
  ASM_SMT_TAC[LAURENT_COEFF_EQ; LAURENT_QEXPAND; LAURENT_CONST; MC_INT_DIV_LMUL;
    int_divides]);;

let LAURENT_QEXPAND_QEXPAND = prove
 (`!(k:A ring) d n z.
        field k /\ ~(d = 0) /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k d (laurent_qexpand k n z) =
            laurent_qexpand k (d * n) z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0] THEN
  ASM_SMT_TAC[int_divides; MC_INT_DIV_LMUL; INT_OF_NUM_MUL; INT_MUL_ASSOC;
    MULT_EQ_0]);;

let LAURENT_QEXPAND_ZPOLY2 = prove
 (`!(k:A ring) c m d (x:((1->num)->A)#((1->num)->A)->bool) y.
        field k /\ ~(d = 0) /\
        x IN ring_carrier(laurent_field k) /\
        y IN ring_carrier(laurent_field k)
        ==> laurent_qexpand k d (laurent_zpoly2 k c m x y) =
            laurent_zpoly2 k c m (laurent_qexpand k d x)
                                 (laurent_qexpand k d y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[LAURENT_ZPOLY2] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
    o_DEF; FINITE_NUMSEG; RING_MUL; RING_SUM; RING_POW; RING_OF_INT;
    LAURENT_CONST; LAURENT_QEXPAND_CONST]));;

let FFK_INT_POWSER_CARRIER = prove
 (`!p:(1->num)->int. p IN ring_carrier(powser_ring integer_ring (:1))`,
  REWRITE_TAC[IN_POWSER_RING_CARRIER_COEFF; INTEGER_RING; IN_UNIV]);;

let RING_OF_INT_POWSER_CARRIER = prove
 (`!(k:A ring) (p:(1->num)->int).
        (\m. ring_of_int k (p m)) IN ring_carrier(powser_ring k (:1))`,
  REWRITE_TAC[IN_POWSER_RING_CARRIER_COEFF; COEFF; RING_OF_INT]);;

let INT_SERIES_C_LAURENT_CARRIER = prove
 (`!(k:A ring) p.
        field k ==> int_series_c k p IN ring_carrier(laurent_field k)`,
  SIMP_TAC[INT_SERIES_C; LRF_EMBED; RING_OF_INT_POWSER_CARRIER]);;

let RING_HOMOMORPHISM_INT_SERIES_C = prove
 (`!k:A ring.
        field k
        ==> ring_homomorphism(powser_ring integer_ring (:1),laurent_field k)
                             (int_series_c k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `int_series_c (k:A ring) = laurent_embed k o (\p. ring_of_int k o p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; INT_SERIES_C; o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_RINGS;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; LRF_BASICS;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* q-stretches of images of integer series and of their ratios.              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_INT_SERIES_C =
  prove
 (`!(k:A ring) n (p:(1->num)->int).
        field k /\ ~(n = 0)
        ==> laurent_qexpand k n (int_series_c k p) =
            int_series_c k (\m. if n divides m one then p (\v:1. m one DIV n)
              else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; LRF_EMBED; RING_OF_INT_POWSER_CARRIER] THEN
  X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED;
    RING_OF_INT_POWSER_CARRIER; COEFF] THEN
  ASM_CASES_TAC `&0 <= i:int` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o REWRITE_RULE[GSYM
     INT_OF_NUM_EXISTS]) THEN
    REWRITE_TAC[GSYM num_divides; INT_OF_NUM_DIV; NUM_OF_INT_OF_NUM; INT_POS]
      THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0];
    ASM_SMT_TAC[INT_LE_MUL]]);;

let LAURENT_QEXPAND_DIV_INT_SERIES_C =
  prove
 (`!(k:A ring) n (f:(1->num)->int) (g:(1->num)->int).
        field k /\ ~(n = 0) /\ ~(int_series_c k g = ring_0 (laurent_field k))
        ==> ~(int_series_c k (\m. if n divides m one then g (\v:1. m one DIV n)
          else &0) =
              ring_0 (laurent_field k)) /\
            laurent_qexpand k n (ring_div (laurent_field k) (int_series_c k f)
              (int_series_c k g)) =
            ring_div (laurent_field k)
              (int_series_c k (\m. if n divides m one then f (\v:1. m one DIV
                n) else &0))
              (int_series_c k (\m. if n divides m one then g (\v:1. m one DIV
                n) else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_INT_SERIES_C] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1; RING_HOMOMORPHISM_1;
    FIELD_NONTRIVIAL; RING_HOMOMORPHISM_MUL; FIELD_HOMOMORPHISM_INV;
    ring_monomorphism; RING_HOMOMORPHISM_0; RING_0; ring_div; RING_INV;
    LAURENT_FIELD; INT_SERIES_C_LAURENT_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Integer polynomial identities in two ratios transfer from Q.              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ZPOLY2_TRANSFER_QP59_RING_POW_DIV_CLEAR = prove
 (`!r x y:A b m.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(y = ring_0 r) /\ b <= m
        ==> ring_mul r (ring_pow r y m) (ring_pow r (ring_div r x y) b) =
            ring_mul r (ring_pow r x b) (ring_pow r y (m - b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r y b) (ring_pow r (ring_inv r y) b) = ring_1 r:A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_POW_ADD; RING_MUL_POW; RING_INV; RING_POW;
    RING_RULE `ring_mul r a b = ring_1 r ==> ring_mul r (ring_mul r a d)
    (ring_mul r c b) = ring_mul r c (d:A)`]);;

let RING_SUM_POW_DIV_CLEAR = prove
 (`!r (t:num->A) m x y.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(y = ring_0 r) /\ (!j. t j IN ring_carrier r)
        ==> ring_mul r (ring_pow r y m)
             (ring_sum r (0..m)
               (\j. ring_mul r (t j) (ring_pow r (ring_div r x y) j))) =
            ring_sum r (0..m)
             (\j. ring_mul r (t j)
                   (ring_mul r (ring_pow r x j) (ring_pow r y (m - j))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_div r x (y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_POW; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LAURENT_ZPOLY2_TRANSFER_QP59_RING_POW_DIV_CLEAR] THEN
  RING_TAC);;

let LAURENT_ZPOLY2_INT_SERIES_C_CLEAR = prove
 (`!(k:A ring) (c:num->num->int) m f g f' g'.
        field k /\
        ~(int_series_c k g = ring_0 (laurent_field k)) /\
        ~(int_series_c k g' = ring_0 (laurent_field k))
        ==> ring_mul (laurent_field k)
             (ring_pow (laurent_field k) (int_series_c k g) m)
             (ring_mul (laurent_field k)
               (ring_pow (laurent_field k) (int_series_c k g') m)
               (laurent_zpoly2 k c m
                 (ring_div (laurent_field k)
                   (int_series_c k f) (int_series_c k g))
                 (ring_div (laurent_field k)
                   (int_series_c k f') (int_series_c k g')))) =
            int_series_c k
             (ring_sum (powser_ring integer_ring (:1)) (0..m)
               (\a. ring_mul (powser_ring integer_ring (:1))
                     (ring_sum (powser_ring integer_ring (:1)) (0..m)
                       (\b. ring_mul (powser_ring integer_ring (:1))
                             (ring_of_int (powser_ring integer_ring (:1))
                                          (c a b))
                             (ring_mul (powser_ring integer_ring (:1))
                               (ring_pow (powser_ring integer_ring (:1)) f b)
                               (ring_pow (powser_ring integer_ring (:1)) g
                                         (m - b)))))
                     (ring_mul (powser_ring integer_ring (:1))
                       (ring_pow (powser_ring integer_ring (:1)) f' a)
                       (ring_pow (powser_ring integer_ring (:1)) g'
                                 (m - a)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (k:A ring)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. int_series_c (k:A ring) p IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_SERIES_C_LAURENT_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[LAURENT_ZPOLY2] THEN DISCH_THEN(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
      MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; o_DEF; FINITE_NUMSEG;
      FFK_INT_POWSER_CARRIER]) THEN
  ASM_SIMP_TAC[RING_SUM_POW_DIV_CLEAR; RING_SUM;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`)))] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; RING_SUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL; RING_POW; RING_SUM; RING_OF_INT;
               RING_SUM_POW_DIV_CLEAR]);;

let RING_MONOMORPHISM_INT_SERIES_C = prove
 (`!k:A ring.
        field k /\ ring_char k = 0
        ==> ring_monomorphism(powser_ring integer_ring (:1),laurent_field k)
                             (int_series_c k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `int_series_c (k:A ring) = laurent_embed k o (\p. ring_of_int k o p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; INT_SERIES_C; o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_POWSER_RINGS; LAURENT_FIELD;
               RING_MONOMORPHISM_INTEGER_RING_OF_INT]);;

let LAURENT_ZPOLY2_TRANSFER_TR = prove
 (`!(k:A ring) p.
        field k /\
        int_series_c rational_field p = ring_0 (laurent_field rational_field)
        ==> int_series_c k p = ring_0 (laurent_field k)`,
  ASM_SMT_TAC[RING_MONOMORPHISM_INT_SERIES_C; RING_MONOMORPHISM_EQ_0;
    FFK_INT_POWSER_CARRIER; FIELD_RATIONAL_FIELD; RING_CHAR_RATIONAL_FIELD;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_INT_SERIES_C]);;

let LAURENT_ZPOLY2_TRANSFER =
  prove
 (`!(k:A ring) (c:num->num->int) m f g f' g'.
        field k /\
        ~(int_series_c k g = ring_0 (laurent_field k)) /\ ~(int_series_c k g' =
          ring_0 (laurent_field k)) /\
        laurent_zpoly2 rational_field c m
          (ring_div (laurent_field rational_field) (int_series_c rational_field
            f) (int_series_c rational_field g))
          (ring_div (laurent_field rational_field) (int_series_c rational_field
            f')
                    (int_series_c rational_field g')) =
        ring_0 (laurent_field rational_field)
        ==> laurent_zpoly2 k c m (ring_div (laurent_field k) (int_series_c k f)
          (int_series_c k g))
                                 (ring_div (laurent_field k) (int_series_c k
                                   f') (int_series_c k g')) =
            ring_0 (laurent_field k)`,
  ASM_SMT_TAC[LAURENT_ZPOLY2_TRANSFER_TR; LAURENT_ZPOLY2_INT_SERIES_C_CLEAR;
    FIELD_RATIONAL_FIELD; RING_POW;
    INT_SERIES_C_LAURENT_CARRIER; LAURENT_FIELD; INTEGRAL_DOMAIN_MUL_EQ_0;
    INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL;
    LAURENT_ZPOLY2_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* j as a ratio of images of integer series.                                 *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C_VAR_MUL_NONZERO = prove
 (`!(k:A ring) s.
        field k /\ coeff 0 s = &1
        ==> ~(int_series_c k
               (ring_mul (powser_ring integer_ring (:1))
                         (poly_var integer_ring one) s) =
              ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `coeff 1 (ring_mul (powser_ring integer_ring (:1))
                      (poly_var integer_ring one) s) = &1`
  MP_TAC THENL
   [ASM_SIMP_TAC[POWSER_RING_CLAUSES; COEFF_POLY_VAR_MUL;
                 RING_POWERSERIES_COEFF; INTEGER_RING; IN_UNIV; ARITH];
    ASM_SMT_TAC[COEFF; INT_SERIES_C; LAURENT_COEFF_EMBED; LRF_COEFF_0;
      RING_OF_INT_POWSER_CARRIER; RING_OF_INT_OF_NUM;
      RING_OF_NUM_1; FIELD_NONTRIVIAL]]);;

let MODULAR_JQ_ETA_POW_COEFF_0 = prove
 (`coeff 0 (ring_pow (powser_ring integer_ring (:1))
             (\m:1->num. ring_product (powser_ring integer_ring (:1))
                (1..m one)
                (\j. ring_sub (powser_ring integer_ring (:1))
                       (ring_1 (powser_ring integer_ring (:1)))
                       (ring_pow (powser_ring integer_ring (:1))
                          (poly_var integer_ring one) j)) m) 24) = &1`,
  SIMP_TAC[FFK_INT_POWSER_CARRIER; MATCH_MP RING_HOMOMORPHISM_POW (ISPECL
    [`integer_ring`; `(:1)`] POWSER_RING_HOMOMORPHISM_COEFF_0); COEFF;
    NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES; POWSER_RING_CLAUSES; poly_1;
    poly_const; monomial_1] THEN
  REWRITE_TAC[RING_POW_ONE; INTEGER_RING]);;

let MODULAR_JQ_DENOM_NONZERO =
  prove
   (`!k:A ring.
       field k
       ==> ~(int_series_c k
              (ring_mul (powser_ring integer_ring (:1))
                (poly_var integer_ring one)
                (ring_pow (powser_ring integer_ring (:1))
                  (\m:1->num. ring_product (powser_ring integer_ring (:1))
                     (1..m one)
                    (\j. ring_sub (powser_ring integer_ring (:1))
                           (ring_1 (powser_ring integer_ring (:1)))
                           (ring_pow (powser_ring integer_ring (:1))
                              (poly_var integer_ring one) j)) m) 24)) =
             ring_0 (laurent_field k))`,
    ASM_SMT_TAC[INT_SERIES_C_VAR_MUL_NONZERO; MODULAR_JQ_ETA_POW_COEFF_0]);;

let MODULAR_JQ_RATIO_FL = prove
 (`!f a b u w:A.
     field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
     u IN ring_carrier f /\ w IN ring_carrier f /\ ~(b = ring_0 f) /\
     ring_mul f w u = ring_1 f
     ==> ring_div f (ring_mul f a w) b = ring_div f a (ring_mul f b u)`,
  FIELD_TAC);;

let MODULAR_JQ_RATIO_GL = prove
 (`!(r:B ring) (f:A ring) (h:B->A) p u x.
     field f /\ ring_homomorphism(r,f) h /\
     (!y. y IN ring_carrier r ==> h y IN ring_carrier f) /\
     p IN ring_carrier r /\ u IN ring_carrier r /\ x IN ring_carrier r /\
     ring_unit r u /\ ~(h x = ring_0 f)
     ==> ring_div f (h (ring_mul r p (ring_inv r u))) (h x) =
         ring_div f (h p) (h (ring_mul r x u))`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_MUL_LINV;
    RING_INV; MODULAR_JQ_RATIO_FL]);;

let MODULAR_JQ_RATIO =
    prove
   (`!k:A ring.
       field k
       ==> modular_jq k =
           ring_div (laurent_field k)
            (int_series_c k
              (ring_pow (powser_ring integer_ring (:1))
                (\m:1->num. if m one = 0 then (&1:int)
                            else &240 * &(nsum {d | d divides m one}
                                               (\d. d EXP 3))) 3))
            (int_series_c k
              (ring_mul (powser_ring integer_ring (:1))
                (poly_var integer_ring one)
                (ring_pow (powser_ring integer_ring (:1))
                  (\m:1->num. ring_product (powser_ring integer_ring (:1))
                     (1..m one)
                     (\j. ring_sub (powser_ring integer_ring (:1))
                            (ring_1 (powser_ring integer_ring (:1)))
                            (ring_pow (powser_ring integer_ring (:1))
                               (poly_var integer_ring one) j)) m) 24)))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_t (k:A ring) = int_series_c k (poly_var integer_ring one)`
    ASSUME_TAC THENL
     [REWRITE_TAC[laurent_t; INT_SERIES_C] THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[poly_var; INTEGER_RING; RING_OF_INT_OF_NUM;
        RING_OF_NUM_1; RING_OF_NUM_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[modular_jq; modular_jnum; INT_SERIES_C; MODULAR_JQ_RATIO_GL;
      RING_HOMOMORPHISM_INT_SERIES_C;
      INT_SERIES_C_LAURENT_CARRIER; FFK_INT_POWSER_CARRIER;
      RING_UNIT_POWSER_RING; INTEGER_RING_UNIT; COEFF_0;
      MODULAR_JQ_ETA_POW_COEFF_0; LRF_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* Phi(j, j(q^n)) = 0 over Q gives the identities over any field.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_JQ_PHI_QEXPAND =
  prove
  (`!(k:A ring) c m n d.
        field k /\ ~(n = 0) /\ ~(d = 0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field n (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> laurent_zpoly2 k c m (laurent_qexpand k d (modular_jq k))
              (laurent_qexpand k (d * n) (modular_jq k)) =
            ring_0 (laurent_field k)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
   SUBGOAL_THEN `laurent_zpoly2 (k:A ring) c m (modular_jq k) (laurent_qexpand
     k n (modular_jq k)) =
                 ring_0 (laurent_field k)` ASSUME_TAC THENL
    [ASM_SMT_TAC[MODULAR_JQ_RATIO; LAURENT_QEXPAND_DIV_INT_SERIES_C;
      MODULAR_JQ_DENOM_NONZERO; LAURENT_ZPOLY2_TRANSFER];
     ALL_TAC] THEN
   ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_QEXPAND; MODULAR_JQ_CARRIER;
     GSYM LAURENT_QEXPAND_ZPOLY2; LAURENT_QEXPAND_CARRIER] THEN
   MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
     ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]);;

let LAURENT_QEV_CONST = prove
 (`!c z. z IN upper_halfplane
         ==> ((\m:int. laurent_coeff complex_ring m
                        (laurent_const complex_ring c) *
                       nome (&1) (Cx(real_of_int m) * z)) family_sums c)
              (:int)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\x:int. if x = &0 then c else vec 0:complex` THEN
  REWRITE_TAC[USUMS_DELTA; IN_UNIV] THEN ASM_SMT_TAC[LAURENT_CONST;
    FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; COMPLEX_VEC_0;
    COMPLEX_MUL_LZERO; nome; COMPLEX_MUL_RZERO; complex_div;
    CEXP_0; COMPLEX_MUL_RID]);;

let LAURENT_QEV_SUM = prove
 (`!n g (f:num->complex->complex).
     (!j. j <= n ==> g j IN ring_carrier(laurent_field complex_ring)) /\
     (!j z. j <= n /\ z IN upper_halfplane
            ==> ((\m:int. laurent_coeff complex_ring m (g j) *
                          nome (&1) (Cx(real_of_int m) * z))
                 family_sums (f j z)) (:int))
     ==> !z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m
                            (ring_sum (laurent_field complex_ring) (0..n) g)
                                *
                           nome (&1) (Cx(real_of_int m) * z))
                  family_sums (vsum (0..n) (\j. f j z))) (:int)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM; FIELD_COMPLEX_RING; COMPLEX_RING_SUM;
    FINITE_NUMSEG; GSYM VSUM_COMPLEX_RMUL; USUMS_VSUM; IN_NUMSEG]);;

let LAURENT_QEV_MUL =
  REWRITE_RULE[REAL_LT_01] (ISPEC `&1:real` HASSUM_QPARAM_MUL_LAURENT);;

let LAURENT_QEV_POW = prove
 (`!A (f:complex->complex).
     A IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m A *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums
                            (f z))
               (:int))
     ==> !n z. z IN upper_halfplane
               ==> ((\m:int. laurent_coeff complex_ring m
                              (ring_pow (laurent_field complex_ring) A n) *
                             nome (&1) (Cx(real_of_int m) * z))
                    family_sums (f z pow n)) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[ring_pow; complex_pow; GSYM LAURENT_CONST_1; FIELD_COMPLEX_RING;
      COMPLEX_RING_CLAUSES; LAURENT_QEV_CONST];
    ASM_SIMP_TAC[ring_pow; complex_pow; LAURENT_QEV_MUL; RING_POW]]);;

let LAURENT_QEV_ZPOLY2 = prove
 (`!c m X Y (fx:complex->complex) fy.
     X IN ring_carrier(laurent_field complex_ring) /\
     Y IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\i:int. laurent_coeff complex_ring i X *
                        nome (&1) (Cx(real_of_int i) * z))
               family_sums (fx z)) (:int)) /\
     (!z. z IN upper_halfplane
          ==> ((\i:int. laurent_coeff complex_ring i Y *
                        nome (&1) (Cx(real_of_int i) * z))
               family_sums (fy z)) (:int))
     ==> !z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i
                            (laurent_zpoly2 complex_ring c m X Y) *
                           nome (&1) (Cx(real_of_int i) * z))
                  family_sums (vsum (0..m)
                            (\a. vsum (0..m)
                                  (\b. Cx(real_of_int(c a b)) * fx z pow b) *
                                 fy z pow a))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LAURENT_ZPOLY2; COMPLEX_RING_OF_INT] THEN
  MATCH_MP_TAC LAURENT_QEV_SUM THEN BETA_TAC THEN
    CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUM; RING_POW]; ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC LAURENT_QEV_MUL THEN
  ASM_SIMP_TAC[RING_SUM; RING_POW; LAURENT_QEV_POW]
    THEN
  MATCH_MP_TAC LAURENT_QEV_SUM THEN ASM_SIMP_TAC[RING_MUL; RING_POW;
    LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
      LAURENT_QEV_MUL; LAURENT_QEV_CONST;
    LAURENT_QEV_POW]);;

let MODULAR_JQ_QEV = prove
 (`!z. z IN upper_halfplane
       ==> ((\i:int. laurent_coeff complex_ring i (modular_jq complex_ring) *
                     nome (&1) (Cx(real_of_int i) * z)) family_sums
                         (klein_j z))
            (:int)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `modular_jq complex_ring =
                laurent_coeffmap (rational_field,complex_ring) Cx
                 (modular_jq rational_field)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_JQ_COEFFEMB THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_CX];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD)) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
    RING_HOMOMORPHISM_RATIONAL_CX; klein_j; HASSUM_JQ_QPARAM]);;

let LAURENT_QEV_QEXPAND = prove
 (`!A (f:complex->complex) N.
     A IN ring_carrier(laurent_field complex_ring) /\ ~(N = 0) /\
     (!z. z IN upper_halfplane
          ==> ((\i:int. laurent_coeff complex_ring i A *
                        nome (&1) (Cx(real_of_int i) * z)) family_sums
                            (f z))
               (:int))
     ==> !z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i
                            (laurent_qexpand complex_ring N A) *
                           nome (&1) (Cx(real_of_int i) * z))
                  family_sums (f(Cx(&N) * z))) (:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(&N) * z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]; ALL_TAC]
    THEN
  SUBGOAL_THEN `!m:int. (&N * m) div &N = m /\ (&N:int) divides &N * m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[int_divides; INT_DIV_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_COMPLEX_RING] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`(:int)`; `IMAGE (\m:int. &N * m) (:int)`;
    rand(rator(rator w)); rand(rator w)] FAMILY_SUMS_SUPERSET)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; int_divides;
     COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN SUBST1_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`\m:int. &N * m`; `(:int)`;
    rand(rator(rator w)); rand(rator w)] FAMILY_SUMS_REINDEX)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&N) * z`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_DEF] THEN X_GEN_TAC `m:int` THEN
  ASM_REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let LAURENT_QEV_0 = prove
 (`!z. ((\i:int. laurent_coeff complex_ring i
                  (ring_0 (laurent_field complex_ring)) *
                 nome (&1) (Cx(real_of_int i) * z)) family_sums Cx(&0))
       (:int)`,
  SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
           COMPLEX_MUL_LZERO; USUMS_ZERO]);;

let MODULAR_JQ_PHI_QEV = prove
 (`!c m N.
     ~(N = 0)
     ==> !z. z IN upper_halfplane
             ==> ((\i:int. laurent_coeff complex_ring i
                            (laurent_zpoly2 complex_ring c m
                              (modular_jq complex_ring)
                              (laurent_qexpand complex_ring N
                                (modular_jq complex_ring))) *
                           nome (&1) (Cx(real_of_int i) * z))
                  family_sums (vsum (0..m)
                            (\a. vsum (0..m)
                                  (\b. Cx(real_of_int(c a b)) *
                                       klein_j z pow b) *
                                 klein_j(Cx(&N) * z) pow a))) (:int)`,
  ASM_SIMP_TAC[LAURENT_QEV_ZPOLY2; MODULAR_JQ_QEV; LAURENT_QEV_QEXPAND;
    MODULAR_JQ_CARRIER; LAURENT_QEXPAND_CARRIER; FIELD_COMPLEX_RING]);;

let MODULAR_JQ_PHI_COMPLEX_EQ_0 = prove
 (`!c m N.
     ~(N = 0)
     ==> (laurent_zpoly2 complex_ring c m (modular_jq complex_ring)
           (laurent_qexpand complex_ring N (modular_jq complex_ring)) =
          ring_0 (laurent_field complex_ring) <=>
          !z. z IN upper_halfplane
              ==> vsum (0..m)
                   (\a. vsum (0..m)
                         (\b. Cx(real_of_int(c a b)) * klein_j z pow b) *
                        klein_j(Cx(&N) * z) pow a) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_JQ_PHI_QEV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "q") THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "q" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL LAURENT_QEV_0) THEN MESON_TAC[FAMILY_SUMS_UNIQUE];
    DISCH_THEN(LABEL_TAC "v") THEN
    MATCH_MP_TAC(ISPEC `&1:real` LAURENT_QPARAM_COEFF_UNIQUE) THEN
    EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SMT_TAC[LAURENT_ZPOLY2_IN_CARRIER; RING_0; LAURENT_QEV_0]]);;

let MODULAR_POLYNOMIAL_DATA_CX_COEFF_MP1_TRANSFER =
  prove
   (`!N (c:num->num->int) m.
     ~(N = 0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> !z. z IN upper_halfplane
             ==> vsum (0..m)
                  (\a. vsum (0..m)
                        (\b. Cx(real_of_int(c a b)) * klein_j z pow b) *
                       klein_j(Cx(&N) * z) pow a) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MODULAR_JQ_PHI_COMPLEX_EQ_0] THEN
  MP_TAC(ISPECL [`complex_ring`; `c:num->num->int`; `m:num`; `N:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1;
               MODULAR_JQ_CARRIER]);;

let MODULAR_POLYNOMIAL_DATA_VSUM_PAD = prove
 (`!(f:num->num->complex) x y n1 n2 L.
     n1 <= L /\ n2 <= L /\ (!a b. n1 < a \/ n2 < b ==> f a b = Cx(&0))
     ==> vsum (0..n1) (\a. vsum (0..n2) (\b. f a b * x b) * y a) =
         vsum (0..L) (\a. vsum (0..L) (\b. f a b * x b) * y a)`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `vsum (0..n1) (\a. vsum (0..L) (\b.
    (f:num->num->complex) a b * x b) * y a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET_NUMSEG; IN_NUMSEG; LE_0; NOT_LE; COMPLEX_VEC_0;
      COMPLEX_MUL_LZERO];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET_NUMSEG; IN_NUMSEG; LE_0; NOT_LE; COMPLEX_VEC_0;
      COMPLEX_MUL_LZERO; VSUM_EQ_0]]);;

let MODULAR_POLYNOMIAL_DATA_CX_COEFF =
  prove
   (`!N (c:num->num->int) m.
       ~(N = 0) /\
       (!a b. m < a \/ m < b ==> c a b = &0) /\
       (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
       (!a b. dedekind_psi N < a ==> c a b = &0) /\
       laurent_zpoly2 rational_field c m (modular_jq rational_field)
        (laurent_qexpand rational_field N (modular_jq rational_field)) =
       ring_0 (laurent_field rational_field)
       ==> !k i. Cx(real_of_int(c k i)) = modular_polynomial N k i`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL) THEN
    ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI] THEN STRIP_TAC THEN
    MP_TAC(SPEC `N:num` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `dedekind_psi N <= N * dedekind_psi N` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `p <= N * p <=> 1 * p <= N * p`;
                  LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `L = m + N * dedekind_psi N` THEN
    SUBGOAL_THEN
     `!k i. dedekind_psi N - 1 < k \/ L < i
            ==> Cx(real_of_int(c k i)) - modular_polynomial N k i = Cx(&0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_0] THEN REPEAT STRIP_TAC THENL
       [ASM_SMT_TAC[];
        SUBGOAL_THEN `m < i /\ N * dedekind_psi N < i` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[int_of_num_th]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `dedekind_psi N - 1`; `L:num`;
                   `\k i. Cx(real_of_int((c:num->num->int) k i)) -
                          modular_polynomial N k i`]
           MODULAR_POLYNOMIAL_MINIMAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\k i. Cx(real_of_int((c:num->num->int) k i)) -
               modular_polynomial N k i`;
        `\i. klein_j z pow i`; `\k. klein_j(Cx(&N) * z) pow k`;
        `dedekind_psi N - 1`; `L:num`; `L:num`]
        MODULAR_POLYNOMIAL_DATA_VSUM_PAD) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
      MATCH_MP_TAC(COMPLEX_RING
       `a = Cx(&0) /\ b = Cx(&0) ==> a - b = Cx(&0)`) THEN
      CONJ_TAC THENL
       [MP_TAC(SPEC_ALL MODULAR_POLYNOMIAL_DATA_CX_COEFF_MP1_TRANSFER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(MESON[] `a = b ==> a = Cx(&0) ==> b = Cx(&0)`) THEN
        MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_VSUM_PAD THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[int_of_num_th] THEN
        ASM_ARITH_TAC;
        MP_TAC(SPECL [`N:num`; `z:complex`] MODULAR_POLYNOMIAL_ROOT) THEN
        ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI] THEN
        MATCH_MP_TAC(MESON[] `a = b ==> a = Cx(&0) ==> b = Cx(&0)`) THEN
        MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_VSUM_PAD THEN
        REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_SMT_TAC[]]];
      DISCH_THEN(LABEL_TAC "min")] THEN
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    ASM_CASES_TAC `dedekind_psi N - 1 < k \/ (L:num) < i` THENL
     [ASM_SIMP_TAC[]; REMOVE_THEN "min" MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the modular polynomial data.                                 *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_ZPOLY2 = prove
 (`!(k:A ring) (l:B ring) h c m x y.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier(laurent_field k) /\
        y IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,l) h (laurent_zpoly2 k c m x y) =
            laurent_zpoly2 l c m (laurent_coeffmap (k,l) h x)
                                 (laurent_coeffmap (k,l) h y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[LAURENT_ZPOLY2] THEN DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th;
      MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      o_DEF; FINITE_NUMSEG; RING_MUL; RING_SUM; RING_POW; RING_OF_INT;
      LAURENT_CONST; LAURENT_COEFFMAP_CONST;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(k,l) (h:A->B)`)]));;

let MODULAR_POLYNOMIAL_DATA_RATIONAL_OF_COMPLEX =
  prove
   (`!(c:num->num->int) m N.
       ~(N = 0) /\
       laurent_zpoly2 complex_ring c m (modular_jq complex_ring)
        (laurent_qexpand complex_ring N (modular_jq complex_ring)) =
       ring_0 (laurent_field complex_ring)
       ==> laurent_zpoly2 rational_field c m (modular_jq rational_field)
            (laurent_qexpand rational_field N (modular_jq rational_field)) =
           ring_0 (laurent_field rational_field)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_SMT_TAC[LAURENT_ZPOLY2_IN_CARRIER; RING_0; LAURENT_COEFFMAP_ZPOLY2;
      MODULAR_JQ_CARRIER; LAURENT_QEXPAND_CARRIER; FIELD_RATIONAL_FIELD;
      FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RATIONAL_CX; MODULAR_JQ_COEFFMAP;
      MODULAR_JQ_COEFFMAP_QEXPAND; RING_HOMOMORPHISM_0;
      RING_HOMOMORPHISM_LAURENT_COEFFMAP]);;

let MODULAR_POLYNOMIAL_DATA_COMPLEX_ID =
  prove
   (`!N (c:num->num->int) m.
       ~(N = 0) /\ N * dedekind_psi N <= m /\
       (!a b. Cx(real_of_int(c a b)) = modular_polynomial N a b)
       ==> laurent_zpoly2 complex_ring c m (modular_jq complex_ring)
            (laurent_qexpand complex_ring N (modular_jq complex_ring)) =
           ring_0 (laurent_field complex_ring)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_JQ_PHI_COMPLEX_EQ_0] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `z:complex`] MODULAR_POLYNOMIAL_ROOT) THEN
    ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_VSUM_PAD THEN
    ASM_SIMP_TAC[MODULAR_POLYNOMIAL; CARD_HNF_PRIM_DEDEKIND_PSI] THEN
    TRANS_TAC LE_TRANS `N * dedekind_psi N` THEN
    ASM_REWRITE_TAC[ARITH_RULE `p <= N * p <=> 1 * p <= N * p`;
                    LE_MULT_RCANCEL] THEN
    ASM_ARITH_TAC);;

let MODULAR_POLYNOMIAL_DATA_NONEMPTY = prove
 (`!N. ~(N = 0)
       ==> ?(c:num->num->int) m.
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?c:num->num->int. !a b.
                  Cx(real_of_int(c a b)) = modular_polynomial N a b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[MODULAR_POLYNOMIAL_INTEGER;
     int_tybij];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->int`; `N * dedekind_psi N`] THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL) THEN
  ASM_SIMP_TAC[CARD_HNF_PRIM_DEDEKIND_PSI] THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_psi N <= N * dedekind_psi N` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `p <= N * p <=> 1 * p <= N * p`;
                LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (c:num->num->int) a b = &0 <=> modular_polynomial N a b
      = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o SPECL
      [`a:num`; `b:num`]) THEN
    REWRITE_TAC[CX_INJ; int_eq; int_of_num_th];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[CX_INJ];
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC MODULAR_POLYNOMIAL_DATA_RATIONAL_OF_COMPLEX THEN
        ASM_SMT_TAC[MODULAR_POLYNOMIAL_DATA_COMPLEX_ID]]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QJ_SEQ = prove
(`!z:num->complex.
      (!B. eventually (\n. B <= Im(z n)) sequentially)
      ==> ((\n. nome (&1) (z n) * klein_j(z n)) --> Cx(&1)) sequentially`,
GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIM_SEQUENTIALLY; dist] THEN
X_GEN_TAC `e:real` THEN DISCH_TAC THEN
X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC JINV_QEXPANSION THEN
MP_TAC(ISPECL [`&1:real`; `\z. nome (&1) z * klein_j z`;
               `\n. Cx((a:num->real) n)`] QEXPANSION_LIMIT) THEN
ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
ASM_REWRITE_TAC[] THEN
DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
FIRST_X_ASSUM(MP_TAC o SPEC `c:real`) THEN
ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_NEG_SMALL = prove
(`!k e. &0 < k /\ &0 < e ==> ?B. !y. B <= y ==> exp(--(k * y)) < e`,
REPEAT STRIP_TAC THEN EXISTS_TAC `inv(k * e:real)` THEN
X_GEN_TAC `y:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_EXP_NEG] THEN
SUBGOAL_THEN `inv e < exp(k * y)` ASSUME_TAC THENL
 [TRANS_TAC REAL_LTE_TRANS `&1 + k * y:real` THEN
  REWRITE_TAC[REAL_EXP_LE_X] THEN
  SUBGOAL_THEN `inv e <= k * y:real` MP_TAC THENL
   [ALL_TAC; REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`k:real`; `inv(k * e:real)`; `y:real`] REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `a:real = b ==> a <= c ==> b <= c`) THEN
  REWRITE_TAC[REAL_INV_MUL] THEN UNDISCH_TAC `&0 < k:real` THEN
  CONV_TAC REAL_FIELD;
  MP_TAC(SPECL [`inv(e:real)`; `exp(k * y)`] REAL_LT_INV2) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV]]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QRATIO_NULL = prove
(`!z:num->complex l t.
      &0 < l /\ (!B. eventually (\n. B <= Im(z n)) sequentially)
      ==> (l < &1
           ==> ((\n. nome (&1) (z n) / nome (&1) (Cx l * z n + Cx t))
                --> Cx(&0)) sequentially) /\
          (&1 < l
           ==> ((\n. nome (&1) (Cx l * z n + Cx t) / nome (&1) (z n))
                --> Cx(&0)) sequentially)`,
REPEAT GEN_TAC THEN
DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")) THEN
REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_DIV;
            NORM_NOME; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID;
            REAL_DIV_1; GSYM REAL_EXP_SUB] THEN
CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
 [MP_TAC(SPECL [`&2 * pi * (&1 - l)`; `e:real`]
         MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_NEG_SMALL);
  MP_TAC(SPECL [`&2 * pi * (l - &1)`; `e:real`]
         MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_NEG_SMALL)] THEN
ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_SUB_LT; REAL_OF_NUM_LT; ARITH] THEN
DISCH_THEN(X_CHOOSE_THEN `B:real` (LABEL_TAC "b")) THEN
USE_THEN "ev" (MP_TAC o SPEC `B:real`) THEN
REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN ASM_SMT_TAC[]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_FACTOR_LIM = prove
(`!z:num->complex l t.
      &0 < l /\ (!B. eventually (\n. B <= Im(z n)) sequentially)
      ==> (l < &1
           ==> ((\n. (klein_j(z n) - klein_j(Cx l * z n + Cx t)) *
                     nome (&1) (z n)) --> Cx(&1)) sequentially) /\
          (&1 < l
           ==> ((\n. (klein_j(z n) - klein_j(Cx l * z n + Cx t)) *
                     nome (&1) (Cx l * z n + Cx t)) --> --Cx(&1))
               sequentially)`,
REPEAT GEN_TAC THEN
DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")) THEN
SUBGOAL_THEN
 `!B. eventually (\n. B <= Im(Cx l * (z:num->complex) n + Cx t))
                 sequentially`
(LABEL_TAC "ew") THENL
 [X_GEN_TAC `B:real` THEN USE_THEN "ev" (MP_TAC o SPEC `B / l:real`) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; IM_ADD; IM_MUL_CX; IM_CX;
    REAL_LE_LDIV_EQ];
  ALL_TAC] THEN
MP_TAC(SPEC_ALL MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QRATIO_NULL)
  THEN
ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
MP_TAC(SPEC_ALL MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QJ_SEQ) THEN
MP_TAC(SPEC `\n. Cx l * (z:num->complex) n + Cx t`
       MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QJ_SEQ) THEN
ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
 [SUBGOAL_THEN
   `!n. (klein_j((z:num->complex) n) - klein_j(Cx l * z n + Cx t)) *
        nome (&1) (z n) =
        nome (&1) (z n) * klein_j(z n) -
        (nome (&1) (Cx l * z n + Cx t) * klein_j(Cx l * z n + Cx t)) *
        (nome (&1) (z n) / nome (&1) (Cx l * z n + Cx t))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `~(nome (&1) (Cx l * z(n:num) + Cx t) = Cx(&0))`
    MP_TAC THENL [REWRITE_TAC[nome; CEXP_NZ]; CONV_TAC COMPLEX_FIELD];
    SUBST1_TAC(COMPLEX_RING `Cx(&1) = Cx(&1) - Cx(&1) * Cx(&0)`) THEN
    ASM_SIMP_TAC[LIM_SUB; LIM_COMPLEX_MUL]];
  SUBGOAL_THEN
   `!n. (klein_j((z:num->complex) n) - klein_j(Cx l * z n + Cx t)) *
        nome (&1) (Cx l * z n + Cx t) =
        (nome (&1) (z n) * klein_j(z n)) *
        (nome (&1) (Cx l * z n + Cx t) / nome (&1) (z n)) -
        nome (&1) (Cx l * z n + Cx t) * klein_j(Cx l * z n + Cx t)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `~(nome (&1) (z(n:num)) = Cx(&0))`
    MP_TAC THENL [REWRITE_TAC[nome; CEXP_NZ]; CONV_TAC COMPLEX_FIELD];
    SUBST1_TAC(COMPLEX_RING `--Cx(&1) = Cx(&1) * Cx(&0) - Cx(&1)`) THEN
    ASM_SIMP_TAC[LIM_SUB; LIM_COMPLEX_MUL]]]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_VSUM_DIAG = prove
(`!c:num->num->complex K J x.
      (!k i. K < k \/ J < i ==> c k i = Cx(&0))
      ==> vsum(0..K) (\k. vsum(0..J) (\i. c k i * x pow i) * x pow k) =
          vsum(0..K+J) (\s. vsum(0..s) (\a. c a (s - a)) * x pow s)`,
REPEAT STRIP_TAC THEN
SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; VSUM_VSUM_PRODUCT] THEN
CONV_TAC SYM_CONV THEN TRANS_TAC EQ_TRANS `vsum (IMAGE (\(k,i). (k + i,k)) {k,i
  | k IN 0..K /\ i IN 0..J}) (\(s,a). c a (s - a) * (x:complex) pow s)` THEN
CONJ_TAC THENL
 [MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
              IN_NUMSEG; LE_0; IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
  MP_TAC(ISPECL [`(\(k,i). (k + i,k)):num#num->num#num`;
                 `(\(s,a). c a (s - a) * (x:complex) pow s)`;
                 `{k,i | k IN 0..K /\ i IN 0..J}`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_PRODUCT; FINITE_NUMSEG; FORALL_PAIR_THM; PAIR_EQ] THEN
    ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM; IN_ELIM_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD] THEN
  CONV_TAC COMPLEX_RING]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_POLY_LEAD_LIM = prove
(`!p:num->complex M D w Q.
      D <= M /\ (!s. D < s ==> p s = Cx(&0)) /\
      ((\n. w n * Q n) --> Cx(&1)) sequentially /\
      (Q --> Cx(&0)) sequentially
      ==> ((\n. vsum(0..M) (\s. p s * w n pow s) * Q n pow D) --> p D)
          sequentially`,
REPEAT STRIP_TAC THEN
SUBGOAL_THEN
 `!n. vsum(0..M) (\s. (p:num->complex) s * (w:num->complex) n pow s) *
      (Q:num->complex) n pow D =
      vsum(0..D) (\s. p s * (w n * Q n) pow s * Q n pow (D - s))`
 (fun th -> REWRITE_TAC[th]) THENL
 [GEN_TAC THEN
  SUBGOAL_THEN `vsum(0..M) (\s. p s * (w:num->complex) n pow s) =
                vsum(0..D) (\s. p s * w n pow s)` SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; IN_NUMSEG; LE_0; NOT_LE; COMPLEX_MUL_LZERO;
      COMPLEX_VEC_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `s:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(Q:num->complex) n pow D = Q n pow s * Q n pow (D - s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING];
  ALL_TAC] THEN
SUBGOAL_THEN
 `(p:num->complex) D =
  vsum(0..D) (\s. p s * Cx(&1) pow s * Cx(&0) pow (D - s))`
SUBST1_TAC THENL
 [CONV_TAC SYM_CONV THEN TRANS_TAC EQ_TRANS `vsum(0..D) (\s. if s = D then
    (p:num->complex) D else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ_NUMSEG; complex_pow; COMPLEX_POW_ONE;
     COMPLEX_MUL_RID; COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]];
  ALL_TAC] THEN
MATCH_MP_TAC LIM_VSUM THEN ASM_SIMP_TAC[FINITE_NUMSEG; LIM_COMPLEX_MUL;
  LIM_CONST; LIM_COMPLEX_POW]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_RATIO_LIM = prove
(`!A k u v L.
      &0 < k /\
      ((\n. A n * exp(--(k * &n * u))) ---> &1) sequentially /\
      ((\n. A n * exp(--(k * &n * v))) ---> L) sequentially
      ==> L = &0 \/ L = &1`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `!c. &0 < c ==> ((\n. exp(--(c * &n))) ---> &0) sequentially`
(LABEL_TAC "z") THENL
 [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO; REAL_ABS_EXP] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `e:real`]
         MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_NEG_SMALL) THEN
  ASM_SMT_TAC[REAL_ARCH_SIMPLE];
  ALL_TAC] THEN
ASM_CASES_TAC `u:real = v` THENL
 [DISJ2_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SMT_TAC[REALLIM_UNIQUE; TRIVIAL_LIMIT_SEQUENTIALLY];
  ALL_TAC] THEN
FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
 (REAL_ARITH `~(u:real = v) ==> u < v \/ v < u`)) THENL
 [DISJ1_TAC THEN
  MATCH_MP_TAC(ISPECL [`sequentially`; `\n. A n * exp(--(k * &n * v))`]
    REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN
   `!n. A n * exp(--(k * &n * v)) =
        (A n * exp(--(k * &n * u))) * exp(--((k * (v - u)) * &n))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_EXP_ADD];
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `&0 = &1 * &0:real`) THEN
  MATCH_MP_TAC REALLIM_MUL THEN
  ASM_SMT_TAC[REAL_LT_MUL];
  SUBGOAL_THEN `&1:real = &0` MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(ISPECL [`sequentially`; `\n. A n * exp(--(k * &n * u))`]
    REALLIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN
   `!n. A n * exp(--(k * &n * u)) =
        (A n * exp(--(k * &n * v))) * exp(--((k * (u - v)) * &n))`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_EXP_ADD];
    ALL_TAC] THEN
  SUBST1_TAC(REAL_ARITH `&0 = L * &0:real`) THEN
  MATCH_MP_TAC REALLIM_MUL THEN
  ASM_SMT_TAC[REAL_LT_MUL]]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_HNF_AFFINE = prove
(`!N M. ~(N = 0) /\ ~(?k. N = k * k) /\ M IN hnf_prim N
       ==> ?l t. &0 < l /\ ~(l = &1) /\
                 !z. fractional_linear M z = Cx l * z + Cx t`,
REPEAT GEN_TAC THEN REWRITE_TAC[hnf_prim; hecke_matrices; IN_ELIM_THM] THEN
DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
 (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
   (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) ASSUME_TAC))) THEN
ASM_REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
MAP_EVERY EXISTS_TAC [`&a / &d:real`; `&b / &d:real`] THEN
SUBGOAL_THEN `~(d = 0) /\ ~(a = 0) /\ ~(a = d)` STRIP_ASSUME_TAC THENL
 [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
CONJ_TAC THENL
 [ASM_SMT_TAC[REAL_LT_DIV];
  ALL_TAC] THEN
CONJ_TAC THENL
 [ASM_SIMP_TAC[REAL_FIELD `~(d = &0:real) ==> (a / d = &1 <=> a = d)`;
               REAL_OF_NUM_EQ];
  ALL_TAC] THEN
X_GEN_TAC `z:complex` THEN
REWRITE_TAC[CX_DIV; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
UNDISCH_TAC `~(d = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
CONV_TAC COMPLEX_FIELD);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_PROD_LIM = prove
(`!S:A->bool l t.
   FINITE S /\ (!M. M IN S ==> &0 < l M /\ ~(l M = &1))
   ==> ((\n. cproduct S
              (\M. (klein_j(ii * Cx(&n)) -
                    klein_j(Cx(l M) * (ii * Cx(&n)) + Cx(t M))) *
                   (if l M < &1:real then nome (&1) (ii * Cx(&n))
                    else nome (&1) (Cx(l M) * (ii * Cx(&n)) + Cx(t M)))))
        --> cproduct S (\M. if l M < &1:real then Cx(&1) else --Cx(&1)))
       sequentially /\
       (!n. norm(cproduct S
              (\M. if l M < &1:real then nome (&1) (ii * Cx(&n))
                   else nome (&1) (Cx(l M) * (ii * Cx(&n)) + Cx(t M)))) =
            exp(--(&2 * pi * &n * sum S (\M. max (&1) (l M)))))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
CONJ_TAC THENL
 [MATCH_MP_TAC LIM_CPRODUCT THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `M:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:A`) THEN ASM_SIMP_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. ii * Cx(&n)`; `(l:A->real) M`; `(t:A->real) M`]
    MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_FACTOR_LIM) THEN
  ASM_SMT_TAC[IM_MUL_II; RE_CX; EVENTUALLY_SEQUENTIALLY; REAL_ARCH_SIMPLE];
  X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[NORM_CPRODUCT; GSYM SUM_LMUL;
    GSYM SUM_NEG; REAL_EXP_SUM] THEN
  ASM_SMT_TAC[PRODUCT_EQ; NORM_NOME; IM_ADD; IM_MUL_CX; IM_CX; IM_MUL_II;
    RE_CX]]);;

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_MP_DIAG = prove
(`!N. 2 <= N /\ ~(?k. N = k * k)
     ==> ?D. norm(vsum(0..D) (\a. modular_polynomial N a (D - a))) = &1 /\
             !s. D < s
                 ==> vsum(0..s) (\a. modular_polynomial N a (s - a)) =
                     Cx(&0)`,
GEN_TAC THEN STRIP_TAC THEN
SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
SUBGOAL_THEN
 `!f:num->complex l. (f --> l) sequentially
                     ==> ((\x. norm(f x)) ---> norm l) sequentially`
(LABEL_TAC "nl") THENL
 [REWRITE_TAC[TENDSTO_REAL; o_DEF; LIM_NORM]; ALL_TAC] THEN
SUBGOAL_THEN `!B. eventually (\n. B <= Im(ii * Cx(&n))) sequentially`
(LABEL_TAC "im") THENL
 [ASM_SMT_TAC[IM_MUL_II; RE_CX; EVENTUALLY_SEQUENTIALLY; REAL_ARCH_SIMPLE];
  ALL_TAC] THEN
MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL) THEN ASM_REWRITE_TAC[] THEN
ABBREV_TAC `ps = CARD(hnf_prim N)` THEN
DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mp"))) THEN
ABBREV_TAC `pd = \s. vsum(0..s) (\a. modular_polynomial N a (s - a))` THEN
SUBGOAL_THEN
 `?D. norm((pd:num->complex) D) = &1 /\ !s. D < s ==> pd s = Cx(&0)`
MP_TAC THENL
 [ALL_TAC; EXPAND_TAC "pd" THEN REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC] THEN
SUBGOAL_THEN `!s. ps + N * ps < s ==> (pd:num->complex) s = Cx(&0)`
ASSUME_TAC THENL
 [ASM_SMT_TAC[COMPLEX_VEC_0; VSUM_EQ_0];
  ALL_TAC] THEN
SUBGOAL_THEN
 `!n. 1 <= n
      ==> cproduct (hnf_prim N)
           (\M. klein_j(ii * Cx(&n)) -
            klein_j(fractional_linear M (ii * Cx(&n))))
               =
          vsum(0..ps + N * ps) (\s. pd s * klein_j(ii * Cx(&n)) pow s)`
(LABEL_TAC "pid") THENL
 [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "mp" (MP_TAC o SPECL [`klein_j(ii * Cx(&n))`; `ii * Cx(&n)`]) THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_II; RE_CX; REAL_OF_NUM_LT]
  THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "pd" THEN
  ASM_SIMP_TAC[MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_VSUM_DIAG];
  ALL_TAC] THEN
SUBGOAL_THEN
 `!M. M IN hnf_prim N
      ==> ?l t. &0 < l /\ ~(l = &1) /\
          !z. fractional_linear M z = Cx l * z + Cx t`
MP_TAC THENL
  [ASM_SMT_TAC[MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_HNF_AFFINE];
   ALL_TAC] THEN
DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
DISCH_THEN(X_CHOOSE_THEN `l:mat2->real`
 (X_CHOOSE_THEN `t:mat2->real` (LABEL_TAC "aff"))) THEN
MP_TAC(ISPECL [`hnf_prim N`; `l:mat2->real`; `t:mat2->real`]
  MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_PROD_LIM) THEN
ANTS_TAC THENL
 [ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "n2")) THEN
SUBGOAL_THEN
 `((\n. vsum(0..ps + N * ps) (\s. pd s * klein_j(ii * Cx(&n)) pow s) *
        cproduct (hnf_prim N)
         (\M. if l M < &1:real then nome (&1) (ii * Cx(&n))
              else nome (&1) (Cx(l M) * (ii * Cx(&n)) + Cx(t M)))) -->
   cproduct (hnf_prim N) (\M. if l M < &1:real then Cx(&1) else --Cx(&1)))
  sequentially`
(LABEL_TAC "t2") THENL
 [MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. cproduct (hnf_prim N)
         (\M. (klein_j(ii * Cx(&n)) -
               klein_j(Cx(l M) * (ii * Cx(&n)) + Cx(t M))) *
              (if l M < &1:real then nome (&1) (ii * Cx(&n))
               else nome (&1) (Cx(l M) * (ii * Cx(&n)) + Cx(t M))))` THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_MUL; FINITE_HNF_PRIM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "pid" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
  ALL_TAC] THEN
SUBGOAL_THEN
 `norm(cproduct (hnf_prim N)
        (\M. if l M < &1:real then Cx(&1) else --Cx(&1))) = &1`
(LABEL_TAC "sg") THENL
 [ASM_SIMP_TAC[NORM_CPRODUCT; FINITE_HNF_PRIM] THEN
  TRANS_TAC EQ_TRANS `product (hnf_prim N) (\M:mat2. &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN ASM_SMT_TAC[NORM_NEG; COMPLEX_NORM_CX];
    REWRITE_TAC[PRODUCT_ONE]];
  ALL_TAC] THEN
SUBGOAL_THEN `?s. ~((pd:num->complex) s = Cx(&0))` ASSUME_TAC THENL
 [ONCE_REWRITE_TAC[MESON[] `(?s:num. ~P s) <=> ~(!s. P s)`] THEN
  DISCH_TAC THEN
  REMOVE_THEN "t2" MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`sequentially`; `\n:num. Cx(&0)`; `Cx(&0)`;
   `cproduct (hnf_prim N) (\M. if l M < &1:real then Cx(&1) else --Cx(&1))`]
   LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; LIM_CONST] THEN
  ASM_SMT_TAC[COMPLEX_NORM_0];
  ALL_TAC] THEN
SUBGOAL_THEN
 `?D. ~((pd:num->complex) D = Cx(&0)) /\
      !s. ~(pd s = Cx(&0)) ==> s <= D`
STRIP_ASSUME_TAC THENL
 [MP_TAC(ISPEC `\s. ~((pd:num->complex) s = Cx(&0))` num_MAX) THEN
  ASM_SMT_TAC[];
  ALL_TAC] THEN
EXISTS_TAC `D:num` THEN
SUBGOAL_THEN `!s. D < s ==> (pd:num->complex) s = Cx(&0)` ASSUME_TAC THENL
 [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN
SUBGOAL_THEN `D <= ps + N * ps:num` ASSUME_TAC THENL
 [ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
MP_TAC(ISPECL [`pd:num->complex`; `ps + N * ps:num`; `D:num`;
               `\n. klein_j(ii * Cx(&n))`; `\n. nome (&1) (ii * Cx(&n))`]
  MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_POLY_LEAD_LIM) THEN
ANTS_TAC THENL
 [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    ASM_SIMP_TAC[MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_QJ_SEQ];
    REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO; NORM_NOME;
                IM_MUL_II; RE_CX; REAL_DIV_1] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&2 * pi`; `e:real`]
           MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_NEG_SMALL) THEN
    ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(SPEC `B:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `&n:real`) THEN
    ASM_SMT_TAC[]];
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "t1")] THEN
MP_TAC(ISPECL
 [`\n. norm(vsum(0..ps + N * ps) (\s. pd s * klein_j(ii * Cx(&n)) pow s))`;
  `&2 * pi`; `sum (hnf_prim N) (\M. max (&1) (l M))`; `&D:real`;
  `norm((pd:num->complex) D)`]
    MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_EXP_RATIO_LIM) THEN
ANTS_TAC THENL
 [REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH];
                  ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "nl" (fun nl -> USE_THEN "t2" (MP_TAC o MATCH_MP nl)) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN REMOVE_THEN "sg" SUBST1_TAC THEN
    REMOVE_THEN "n2" (fun th -> REWRITE_TAC[th]);
    USE_THEN "nl" (fun nl -> USE_THEN "t1" (MP_TAC o MATCH_MP nl)) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; NORM_NOME; IM_MUL_II;
                RE_CX; REAL_DIV_1; GSYM REAL_EXP_N]] THEN
  MATCH_MP_TAC(MESON[]
   `(f:num->real) = g ==> (f ---> l) net ==> (g ---> l) net`) THEN
  ASM_SMT_TAC[];
  ASM_REWRITE_TAC[COMPLEX_NORM_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal Phi(x,x) of modular polynomial data for N not a square.      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT =
  prove
 (`!N (c:num->num->int) m.
        2 <= N /\ ~(?k. N = k * k) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field)
        ==> ?D. (isum(0..D) (\a. c a (D - a)) = &1 \/
                 isum(0..D) (\a. c a (D - a)) = -- &1) /\
                !s. D < s ==> isum(0..s) (\a. c a (s - a)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_POLYNOMIAL_DATA_CX_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL_DATA_DIAG_LEADING_UNIT_QP189_MP_DIAG)
    THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SMT_TAC[VSUM_CX; int_isum; COMPLEX_NORM_CX]);;
