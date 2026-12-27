(* ========================================================================= *)
(* Product formula comparison of pressures. The product formula applies to   *)
(* sparse layouts described by separating views                              *)
(* (RH_ACTIVATION_ARCH_PF_VIEW); shifting the score of a graded array        *)
(* proportionally to a budget that makes the coefficients absolutely         *)
(* summable, the cold pressure of the shifted array is bounded by the        *)
(* thermal pressures of the original one at a finite family of thermal       *)
(* samples, up to tau C (RH_ACTIVATION_ARCH_PF_PRESSURE).                    *)
(*                                                                           *)
(*   RH_ACTIVATION_ARCH_PF_VIEW       the product formula on separating      *)
(*                                    views                                  *)
(*   RH_ACTIVATION_ARCH_PF_PRESSURE   the product formula estimate on a      *)
(*                                    graded array with integer coefficients *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_product_formula.ml,                             *)
(* RH/rh_pressure_sector_defs.ml, Tensor/rh_price_view_cost.ml,              *)
(* RH/rh_activation_sample.ml).                                              *)
(*  - The field of the cold price is a:A ring with rh_cold_price a H (which  *)
(*    includes field a); the number field K is k:B ring with                 *)
(*    number_field k, the map from K to the field of the cold price is       *)
(*    i:B->A with ring_homomorphism (k,a) i, and the product formula of H    *)
(*    at i is rh_cold_price_product_formula_at a H k i. A finite set of      *)
(*    finite places is a FINITE subset s of tr_arith_fin_place k; the        *)
(*    weight of the place v is tr_arith_place_weight k (INR v).              *)
(*  - Families of samples are pairs of families av:(B->bool)->A->real and    *)
(*    price:(B->bool)->(real^2)layout->(idx->A)->real option with            *)
(*    rh_cold_price_sample a H k i tau v (av v) (price v) for v IN s, as in  *)
(*    Tensor/rh_price_product_formula.ml; a function q on samples is         *)
(*    q:(B->bool)->(A->real)->((real^2)layout->(idx->A)->real option)->real  *)
(*    applied to the place and the data of the sample.                       *)
(*  - RH_ACTIVATION_ARCH_PF_VIEW: the view is V:(real^2)view with FINITE     *)
(*    carrier; the tensor is TT:idx->B with values in ring_of_integers k on  *)
(*    the carrier; the costs are rh_price_cost a (price v) V                 *)
(*    (\x. i (TT x)) and rh_price_cost a H V (\x. i (TT x)); the             *)
(*    archimedean term is rh_price_arch k (rh_view_carrier V) TT.            *)
(*  - RH_ACTIVATION_ARCH_PF_PRESSURE: K = Q, so the coefficient array is     *)
(*    cf:idx->(idx->num)#(idx->num)->int (integers, as for all signals of    *)
(*    the activation; the map to K is ring_of_int k). The label, row and     *)
(*    tap sets are finite sets Ls, Xs, Is of idx, the degrees are            *)
(*    rh_graded_degs Xs Is, and the sum runs over                            *)
(*    Ls CROSS rh_graded_degs Xs Is (family_summable, through lift, of       *)
(*    Multivariate/family_sums.ml); the budget is a function on degrees,     *)
(*    additive for rh_graded_deg_add; neg, pos are (A)rh_graded with         *)
(*    rh_graded a and the sets Ls, Xs, Is; their coefficients equal          *)
(*    i (ring_of_int k (cf l d)) for l IN Ls and d IN rh_graded_degs Xs Is;  *)
(*    a pressure equal to the real r is                                      *)
(*    rh_graded_pressure a neg H = lib_ereal r.                              *)
(* Only the coefficient array of RH_ACTIVATION_ARCH_PF_PRESSURE is           *)
(* restricted to K = Q; k stays a general number field.                      *)
(* RH_ACTIVATION_ARCH_PF_ARITHMETIC is an auxiliary lemma.                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_sector_defs.ml";;
needs "Tensor/rh_price_view_push.ml";;
needs "RH/rh_activation_arch_word.ml";;
needs "RH/rh_pressure_sector_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The product formula on separating views.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_PF_VIEW = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    (V:(real^2)view) (TT:idx->B) (s:(B->bool)->bool) (tau:real).
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ rh_view_separates V /\
        (?x. x IN rh_view_carrier V /\ ~(TT x = ring_0 k)) /\
        (!x. x IN rh_view_carrier V
             ==> TT x IN ring_carrier (ring_of_integers k)) /\
        FINITE s /\ s SUBSET tr_arith_fin_place k /\ &0 < tau
        ==> ?(av:(B->bool)->A->real)
             (price:(B->bool)->plane_price).
              (!v. v IN s
                   ==> rh_cold_price_sample a H k i tau v (av v) (price v)) /\
              &0 <= sum s (\v. tr_arith_place_weight k (INR v) *
                               (rh_bot_unbot (&0)
                                  (rh_price_cost a (price v) V
                                     (\x. i (TT x))) -
                                rh_bot_unbot (&0)
                                  (rh_price_cost a H V (\x. i (TT x))))) +
                    tau * rh_price_arch k (rh_view_carrier V) TT`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `rh_cold_price_product_formula_at (a:A ring) H (k:B ring) i` THEN
  REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_view_layout (V:(real^2)view)`;
                             `rh_view_expand (k:B ring) (V:(real^2)view) (TT:idx->B)`]) THEN
  ASM_SIMP_TAC[RH_VIEW_LAYOUT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RH_VIEW_SEPARATES_EXPAND_ENCODE; RH_VIEW_EXPAND_OF_NOT_MEM; RING_0;
                RING_OF_INTEGERS; RH_VIEW_ENCODE_IN_SPACE; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_arch (k:B ring) (rh_view_space V) (rh_view_expand k V TT) =
    rh_price_arch k (rh_view_carrier (V:(real^2)view)) (TT:idx->B)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_price_arch; rh_price_arch_eu] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `w:B->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sum (rh_view_space V) (\y. (w:B->real) (rh_view_expand k V TT y) pow 2) =
      sum (rh_view_carrier (V:(real^2)view)) (\x. w ((TT:idx->B) x) pow 2)`
    (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `sum (IMAGE (rh_view_encode V) (rh_view_carrier (V:(real^2)view)))
          (\y. (w:B->real) (rh_view_expand k V (TT:idx->B) y) pow 2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RH_VIEW_ENCODE_IN_SPACE];
        ASM_SMT_TAC[RH_VIEW_EXPAND_OF_NOT_MEM; RH_PRICE_ARCH_PLACE_FACTS]];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUM_IMAGE; RH_VIEW_SEPARATES_INJECTIVE; SUM_EQ; o_THM;
      RH_VIEW_SEPARATES_EXPAND_ENCODE; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_expand (a:A ring) (V:(real^2)view) (\x. (i:B->A) ((TT:idx->B) x)) =
    (\y. i (rh_view_expand k V TT y))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_EXPAND_HOM; RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_price_cost; rh_flex_price_real]);;

(* ------------------------------------------------------------------------- *)
(* Product formula estimate on a graded array.                               *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_ARCH_PF_DEGS_ADD = prove
 (`!(Xs:idx->bool) (Is:idx->bool) d e.
        d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
        ==> rh_graded_deg_add d e IN rh_graded_degs Xs Is`,
  ASM_SIMP_TAC[rh_graded_degs; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL; rh_graded_prod_op;
    rh_graded_fun_op; ADD_CLAUSES]);;

let RH_ACTIVATION_ARCH_PF_BUDGET_SUM = prove
 (`!(Xs:idx->bool) (Is:idx->bool) budget.
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> budget (rh_graded_deg_add d e) = budget d + budget e)
        ==> !n w. (!i:num. i < n ==> w i IN rh_graded_degs Xs Is)
                  ==> iterate rh_graded_deg_add {i:num | i < n} w IN
                      rh_graded_degs Xs Is /\
                      sum {i:num | i < n} (\i. budget (w i)) =
                      budget (iterate rh_graded_deg_add {i:num | i < n} w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`] RH_GRADED_DEG_ADD_MONOIDAL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `z:(idx->num)#(idx->num) = (\x:idx. 0),(\i:idx. 0)` THEN
  SUBGOAL_THEN `(z:(idx->num)#(idx->num)) IN rh_graded_degs Xs Is /\
                rh_graded_deg_add z z = z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL;
                rh_graded_prod_op; rh_graded_fun_op; ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `budget (z:(idx->num)#(idx->num)) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[LT; EMPTY_GSPEC; SUM_CLAUSES; ITERATE_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `w:num->(idx->num)#(idx->num)` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; ITERATE_CLAUSES; SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
    LT_REFL] THEN
  ASM_SMT_TAC[RH_ACTIVATION_ARCH_PF_DEGS_ADD]);;

let RH_ACTIVATION_ARCH_PF_COST_CONGR = prove
 (`!(k:A ring) (P:plane_price) (V:(real^2)view) f g.
        (!x. x IN rh_view_carrier V ==> f x = g x)
        ==> rh_price_cost k P V f = rh_price_cost k P V g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_cost; rh_view_expand] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[FUN_EQ_THM; rh_view_push; RING_SUM_EQ]);;

let RH_ACTIVATION_ARCH_PF_PRODUCT_INTEGRAL = prove
 (`!(k:B ring) (s:num->bool) f.
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier (ring_of_integers k))
        ==> ring_product k s f IN ring_carrier (ring_of_integers k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_1; RING_OF_INTEGERS;
    RING_MUL]);;

let RH_ACTIVATION_ARCH_PF_ARITHMETIC = prove
 (`!(S:C->bool) (w:C->real) M n C0 c arch t0 cst sneg spos r thermal q.
        FINITE S /\ (!v. v IN S ==> &0 <= w v) /\ M = sum S w /\ &0 < n /\
        &0 <= t0 /\ arch <= n * C0 + c /\
        &0 <= sum S (\v. w v * (thermal v - cst)) + t0 * arch /\
        M * (n * r) <= M * (cst + sneg) + t0 * n /\
        M * (spos - sneg) = t0 * c /\
        (!v. v IN S ==> (thermal v + spos) / n <= q v)
        ==> M * r <= sum S (\v. w v * q v) + t0 * (C0 + &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum S (\v. (w:C->real) v * thermal v) + M * spos <=
    n * sum S (\v. w v * q v)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_RMUL; GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(thermal:C->real) v + spos <= n * q v` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`(w:C->real) v`; `n * (q:C->real) v - (thermal v + spos)`]
      REAL_LE_MUL) THEN
    ASM_SIMP_TAC[REAL_SUB_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum S (\v. (w:C->real) v * (thermal v - cst)) =
    sum S (\v. w v * thermal v) - M * cst`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[REAL_SUB_LDISTRIB; SUM_SUB; SUM_RMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t0 * arch <= t0 * (n * C0 + c)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LE_LMUL_EQ (ASSUME `&0 < n`))] THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_ARCH_PF_SECTOR_FINITE = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_l a) /\ FINITE (rh_graded_x a) /\
        FINITE (rh_graded_i a) /\ d IN rh_graded_degrees a
        ==> FINITE (rh_view_carrier (rh_graded_sector_view a n d))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices;
               rh_graded_word_codes] THEN
  MATCH_MP_TAC TR_BASIC_FINITE_IXPROD THEN ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC RH_GRADED_WORD_FINITE_DEG THEN
  UNDISCH_TAC `d IN rh_graded_degrees (a:(A)rh_graded)` THEN
  REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let RH_ACTIVATION_ARCH_PF_SECTOR_INJ = prove
 (`!(a:(A)rh_graded) n d z z'.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        z IN rh_view_carrier (rh_graded_sector_view a n d) /\
        z' IN rh_view_carrier (rh_graded_sector_view a n d) /\
        (!j. j < n
             ==> ixapp {j | j < n} (ixfst z) j = ixapp {j | j < n} (ixfst z') j /\
                 rh_graded_decode a (ixapp {j | j < n} (ixsnd z) j) =
                 rh_graded_decode a (ixapp {j | j < n} (ixsnd z') j))
        ==> z = z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_SECTOR_VIEW_CARRIER) THEN
  ASM_REWRITE_TAC[rh_graded_indices] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ixfst (z:idx) = ixfst (z':idx) /\ ixsnd z = ixsnd z'` MP_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[RH_GRADED_IXPROD_EQ]] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`{i:num | i < n}`;
                         `\i:num. rh_graded_l (a:(A)rh_graded)`;
                         `\i:num. rh_graded_l (a:(A)rh_graded)`]
                 TR_BASIC_IXPI_EXT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ixpow]) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ixsnd (z:idx) IN
    rh_graded_word_codes (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n d` THEN
  UNDISCH_TAC
   `ixsnd (z':idx) IN
    rh_graded_word_codes (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n d` THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                 `n:num`; `d:(idx->num)#(idx->num)`; `w:num->(idx->num)#(idx->num)`]
         RH_GRADED_WORD_CODE) THEN
  ASM_SMT_TAC[RH_GRADED_WORD_CODE; rh_graded_degrees; FUN_EQ_THM; rh_graded_word_decode;
              rh_graded_decode]);;

let RH_ACTIVATION_ARCH_PF_SECTOR_BUDGET = prove
 (`!(a:(A)rh_graded) n d z budget.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        (!d e. d IN rh_graded_degs (rh_graded_x a) (rh_graded_i a) /\
               e IN rh_graded_degs (rh_graded_x a) (rh_graded_i a)
               ==> budget (rh_graded_deg_add d e) = budget d + budget e) /\
        z IN rh_view_carrier (rh_graded_sector_view a n d)
        ==> sum {j:num | j < n}
              (\j. budget (rh_graded_decode a (ixapp {j | j < n} (ixsnd z) j))) =
            budget d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `z IN rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n d)` THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  UNDISCH_TAC
   `ixsnd (z:idx) IN
    rh_graded_word_codes (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n d` THEN
  REWRITE_TAC[rh_graded_word_codes; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                 `n:num`; `d:(idx->num)#(idx->num)`; `w:num->(idx->num)#(idx->num)`]
         RH_GRADED_WORD_CODE) THEN
  UNDISCH_TAC `d IN rh_graded_degrees (a:(A)rh_graded)` THEN
  REWRITE_TAC[rh_graded_degrees] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `sum {j:num | j < n} (\j. budget ((w:num->(idx->num)#(idx->num)) j))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; rh_graded_word_decode; rh_graded_decode]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                 `budget:(idx->num)#(idx->num)->real`]
         RH_ACTIVATION_ARCH_PF_BUDGET_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `w:num->(idx->num)#(idx->num)`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `(w:num->(idx->num)#(idx->num)) IN rh_graded_word rh_graded_deg_add n d` THEN
  SIMP_TAC[rh_graded_word; IN_ELIM_THM]);;

let RH_ACTIVATION_ARCH_PF_PRESSURE = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    (Ls:idx->bool) (Xs:idx->bool) (Is:idx->bool)
    (cf:idx->(idx->num)#(idx->num)->int)
    (budget:(idx->num)#(idx->num)->real).
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        FINITE Ls /\ FINITE Xs /\ FINITE Is /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> budget (rh_graded_deg_add d e) = budget d + budget e) /\
        (!w. w IN infinite_places k
             ==> family_summable (Ls CROSS rh_graded_degs Xs Is)
                   (\p. lift(w (ring_of_int k (cf (FST p) (SND p))) *
                             exp(--(budget (SND p))))))
        ==> ?C. !(s:(B->bool)->bool) M tau (neg:(A)rh_graded)
                 (pos:(A)rh_graded) r
                 (q:(B->bool)->(A->real)->
                    plane_price->real).
                  FINITE s /\ s SUBSET tr_arith_fin_place k /\
                  M = sum s (\v. tr_arith_place_weight k (INR v)) /\
                  &0 < M /\ &0 < tau /\
                  rh_graded a neg /\ rh_graded a pos /\
                  rh_graded_l neg = Ls /\ rh_graded_x neg = Xs /\
                  rh_graded_i neg = Is /\
                  rh_graded_l pos = Ls /\ rh_graded_x pos = Xs /\
                  rh_graded_i pos = Is /\
                  (!n d. rh_graded_sector_view neg n d =
                         rh_graded_sector_view pos n d) /\
                  (!l d. l IN Ls /\ d IN rh_graded_degs Xs Is
                         ==> rh_graded_coeff neg l d = i (ring_of_int k (cf l d))) /\
                  (!l d. l IN Ls /\ d IN rh_graded_degs Xs Is
                         ==> rh_graded_coeff pos l d = i (ring_of_int k (cf l d))) /\
                  (!d. d IN rh_graded_degs Xs Is
                       ==> M * (rh_graded_score pos d - rh_graded_score neg d) =
                           tau * budget d) /\
                  rh_graded_pressure a neg H = lib_ereal r /\
                  (!v av price.
                     v IN s /\ rh_cold_price_sample a H k i tau v av price
                     ==> rh_graded_pressure a pos price =
                         lib_ereal (q v av price))
                  ==> ?(av:(B->bool)->A->real)
                       (price:(B->bool)->plane_price).
                        (!v. v IN s
                             ==> rh_cold_price_sample a H k i tau v (av v)
                                   (price v)) /\
                        M * r <= sum s (\v. tr_arith_place_weight k (INR v) *
                                            q v (av v) (price v)) +
                                 tau * C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(Ls:idx->bool) CROSS rh_graded_degs (Xs:idx->bool) (Is:idx->bool)`;
     `\p:idx#((idx->num)#(idx->num)). ring_of_int (k:B ring)
                                        (cf (FST p) (SND p):int)`;
     `\p:idx#((idx->num)#(idx->num)). (budget:(idx->num)#(idx->num)->real) (SND p)`]
    (INST_TYPE [`:idx`,`:A`] RH_ACTIVATION_ARCH_ARCH_WORDS)) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "C0")) THEN
  EXISTS_TAC `C0 + &1` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "M") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `?n. 0 < n /\
        ?d. d IN rh_graded_degrees neg /\
            rh_graded_sector_nonzero (a:A ring) neg n d /\
            r - tau' / M < rh_graded_rate a neg H n d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `neg:(A)rh_graded`; `H:plane_price`;
                   `lib_ereal (r - tau' / M)`] RH_GRADED_LT_PRESSURE_IFF) THEN
    ASM_SMT_TAC[LIB_EREAL_LT; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_degrees (neg:(A)rh_graded) = rh_graded_degs Xs Is /\
                rh_graded_degrees (pos:(A)rh_graded) = rh_graded_degs Xs Is /\
                rh_graded_decode (pos:(A)rh_graded) = rh_graded_decode neg`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_degrees; FUN_EQ_THM; rh_graded_decode];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (rh_graded_sector_view (neg:(A)rh_graded) n d)) /\
    rh_view_separates (rh_graded_sector_view neg n d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_ARCH_PF_SECTOR_FINITE; RH_GRADED_SECTOR_VIEW_SEPARATES];
    ALL_TAC] THEN
  ABBREV_TAC `lab = \z j. ixapp {j:num | j < n} (ixfst z) j` THEN
  ABBREV_TAC `deg = \z j. rh_graded_decode (neg:(A)rh_graded)
                            (ixapp {j:num | j < n} (ixsnd z) j)` THEN
  ABBREV_TAC `TT = \z. ring_product (k:B ring) {j:num | j < n}
                      (\j. ring_of_int k (cf ((lab:idx->num->idx) z j)
                                             ((deg:idx->num->(idx->num)#(idx->num)) z j)))` THEN
  ABBREV_TAC `VV = rh_graded_sector_view (neg:(A)rh_graded) n d` THEN
  SUBGOAL_THEN
   `!z j. z IN rh_view_carrier (VV:(real^2)view) /\ j < n
          ==> (lab:idx->num->idx) z j IN Ls /\
              (deg:idx->num->(idx->num)#(idx->num)) z j IN rh_graded_degs Xs Is`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`neg:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`]
      RH_GRADED_SECTOR_INDEX) THEN
    MP_TAC(ISPEC `neg:(A)rh_graded` RH_GRADED_DECODE_IN) THEN
    MAP_EVERY EXPAND_TAC ["lab"; "deg"] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (VV:(real^2)view)
        ==> rh_graded_sector (a:A ring) neg n d z = (i:B->A) (TT z) /\
            rh_graded_sector a pos n d z = i (TT z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(i:B->A) (TT z) =
      ring_product (a:A ring) {j:num | j < n}
        (\j. i (ring_of_int (k:B ring)
                 (cf ((lab:idx->num->idx) z j)
                     ((deg:idx->num->(idx->num)#(idx->num)) z j))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "TT" THEN
      MP_TAC(ISPECL
       [`\j:num. ring_of_int (k:B ring)
                   (cf ((lab:idx->num->idx) z j)
                       ((deg:idx->num->(idx->num)#(idx->num)) z j))`;
        `{j:num | j < n}`]
       (MATCH_MP RING_HOMOMORPHISM_PRODUCT
         (ASSUME `ring_homomorphism (k:B ring,a:A ring) i`))) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; RING_OF_INT; o_DEF];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_GRADED_SECTOR_APPLY; RING_PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z0. z0 IN rh_view_carrier (VV:(real^2)view) /\
                     ~((TT:idx->B) z0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_sector_nonzero; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. (TT:idx->B) z IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "TT" THEN
    MATCH_MP_TAC RH_ACTIVATION_ARCH_PF_PRODUCT_INTEGRAL THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[RING_OF_INT; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_arch (k:B ring) (rh_view_carrier (VV:(real^2)view)) TT <=
    &n * C0 + budget (d:(idx->num)#(idx->num))`
  ASSUME_TAC THENL
   [REMOVE_THEN "C0" MATCH_MP_TAC THEN
    EXISTS_TAC `\z j. ((lab:idx->num->idx) z j,
                      (deg:idx->num->(idx->num)#(idx->num)) z j)` THEN
    ASM_REWRITE_TAC[IN_CROSS] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_ARCH_PF_SECTOR_INJ];
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN EXPAND_TAC "deg" THEN
      ASM_SMT_TAC[RH_ACTIVATION_ARCH_PF_SECTOR_BUDGET];
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN EXPAND_TAC "TT" THEN REWRITE_TAC[];
      EXISTS_TAC `z0:idx` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`;
                 `k:B ring`; `i:B->A`; `VV:(real^2)view`; `TT:idx->B`;
                 `s:(B->bool)->bool`; `tau':real`] RH_ACTIVATION_ARCH_PF_VIEW) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `av:(B->bool)->A->real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `price:(B->bool)->plane_price` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_graded_cost (a:A ring) neg H n d =
    rh_price_cost a H VV (\x. (i:B->A) ((TT:idx->B) x)) /\
    !P. rh_graded_cost a pos P n d = rh_price_cost a P VV (\x. i (TT x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_cost; RH_ACTIVATION_ARCH_PF_COST_CONGR]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_sector_nonzero (a:A ring) pos n d` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_sector_nonzero];
    ALL_TAC] THEN
  USE_THEN "M" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RH_ACTIVATION_ARCH_PF_ARITHMETIC THEN
  MAP_EVERY EXISTS_TAC
   [`&n:real`; `budget (d:(idx->num)#(idx->num)):real`;
    `rh_price_arch (k:B ring) (rh_view_carrier (VV:(real^2)view)) TT`;
    `rh_bot_unbot (&0) (rh_price_cost (a:A ring)
        (H:plane_price) (VV:(real^2)view)
        (\x. (i:B->A) ((TT:idx->B) x)))`;
    `rh_graded_score (neg:(A)rh_graded) d`;
    `rh_graded_score (pos:(A)rh_graded) d`;
    `\v:B->bool. rh_bot_unbot (&0)
        (rh_price_cost (a:A ring)
           ((price:(B->bool)->plane_price) v)
           (VV:(real^2)view) (\x. (i:B->A) ((TT:idx->B) x)))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[REAL_LE_INV_EQ; TR_ARITH_PLACE_INV_FINRANK_LE_WEIGHT; tr_arith_place;
                FUN_IN_IMAGE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REMOVE_THEN "M" (K ALL_TAC) THEN
  UNDISCH_TAC `r - tau' / M < rh_graded_rate (a:A ring) neg H n d` THEN
  ASM_SIMP_TAC[rh_graded_rate; REAL_LT_RDIV_EQ; REAL_OF_NUM_LT] THEN
  ABBREV_TAC `X = rh_bot_unbot (&0)
      (rh_price_cost (a:A ring) (H:plane_price)
         (VV:(real^2)view) (\x. (i:B->A) ((TT:idx->B) x))) +
      rh_graded_score (neg:(A)rh_graded) d` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `M * ((r - tau' / M) * &n) <= M * X` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `M * ((r - tau' / M) * &n) = M * &n * r - tau' * &n`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < M` THEN CONV_TAC REAL_FIELD; REAL_ARITH_TAC];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RH_GRADED_RATE_LE_PRESSURE; rh_graded_rate; LIB_EREAL_LE]]);;
