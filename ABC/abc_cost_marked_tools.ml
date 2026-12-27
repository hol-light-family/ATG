(* ========================================================================= *)
(* Three tools for pricing marked tensors, independent of the geometry:      *)
(* pigeonhole an index with tiny price increment; bound entry absolute       *)
(* values using the distinguished position; bound the price by a single      *)
(* local restriction.                                                        *)
(*                                                                           *)
(*   ABC_COST_MARKED_TENSOR_PIGEONHOLE   the pigeonhole                      *)
(*   ABC_COST_MARKED_TENSOR_ABV          the bound of the absolute values    *)
(*   ABC_COST_MARKED_TENSOR_PRICE_LE     the bound of the price              *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_marked_tensor.ml, Tensor/rh_price_defs.ml,         *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - ABC_COST_MARKED_TENSOR_PIGEONHOLE: the index is a number i < N.         *)
(* - ABC_COST_MARKED_TENSOR_ABV: the field is a ring k:A ring with field k;  *)
(*   the absolute value is a function v with absolute_value k v              *)
(*   (ANT/dedekind_absolute.ml). The hypotheses on U and C are asked on the  *)
(*   format X of the inner layout (values in ring_carrier k); the bound      *)
(*   holds at every z of the format ixprod (ixnums m) (ixpow X m).           *)
(* - ABC_COST_MARKED_TENSOR_PRICE_LE: the price H is a cold price,           *)
(*   rh_cold_price k H; the choice between the two factors is the format     *)
(*   ixnums 2 (Ixn 0 for U, Ixn 1 for C, the distinguished factor); the map  *)
(*   f:idx->idx is local (tr_tensor_layout_local) from the layout            *)
(*   tr_tensor_layout_prod (tr_tensor_layout_atom M (ixnums 2)) L to L; the  *)
(*   equations for U and C hold on the format of L, with TT in               *)
(*   ring_carrier k there. The real value of the price is                    *)
(*   rh_flex_price_real H L TT.                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_marked_tensor.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_MARKED_TOOLS_EXP_LEMMA = prove
 (`!t. &0 <= t ==> &1 + t <= exp t`,
  MESON_TAC[REAL_EXP_LE_X]);;

let ABC_COST_MARKED_TENSOR_PIGEONHOLE = prove
 (`!(x:real) (N:num) (f:num->real).
        &1 <= x /\ exp(&1000 * x) <= &N /\ f N - f 1 <= &100 * x
        ==> ?i. i < N /\ 1 <= i /\
                !k. &0 <= k /\ k <= &2 * exp(&100 * x)
                    ==> k * f (i + 1) <= k * f i + &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp(&1000 * x) = exp(&900 * x) * exp(&100 * x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = exp(&100 * x)` THEN
  SUBGOAL_THEN `&2 * e * (&100 * x) <= &N - &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&200 * x`; `exp(&900 * x) - &1`; `e:real`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[ABC_COST_MARKED_TOOLS_EXP_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= N` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_TOOLS_EXP_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i. 1 <= i /\ i < N /\ &2 * e * (f (i + 1) - f i) <= &1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `sum (1..N-1) (\i:num. &1) <
      sum (1..N-1) (\i. &2 * e * (f (i + 1) - f i))`
    MP_TAC THENL
     [ASM_SMT_TAC[SUM_LT_ALL; FINITE_NUMSEG; NUMSEG_EMPTY; IN_NUMSEG];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      let th' = MATCH_MP (ARITH_RULE
        `2 <= N ==> 1 <= N - 1 /\ N - 1 + 1 = N /\ (N - 1 + 1) - 1 = N - 1 /\
                    1 <= N`) th in
      DISCH_THEN(MP_TAC o SIMP_RULE[SUM_LMUL; SUM_DIFFS_ALT; SUM_CONST_NUMSEG;
                                    th'; GSYM REAL_OF_NUM_SUB])) THEN
    MP_TAC(ISPECL [`&2 * e`; `f N - f 1`; `&100 * x`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[ABC_COST_MARKED_TOOLS_EXP_LEMMA];
    ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `&0 <= f (i + 1) - f i` THENL
   [MP_TAC(ISPECL [`k:real`; `&2 * e`; `f (i + 1) - f i`]
      REAL_LE_RMUL) THEN
    ASM_SMT_TAC[];
    MP_TAC(ISPECL [`k:real`; `f(i + 1) - f i`] REAL_LE_MUL) THEN
    MP_TAC(ISPECL [`k:real`; `f i - f (i + 1)`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[]]);;

let ABC_COST_MARKED_TENSOR_ABV = prove
 (`!(k:A ring) (v:A->real) m U C (X:idx->bool) e c z.
        field k /\ absolute_value k v /\ &0 <= e /\
        (!x. x IN X ==> U x IN ring_carrier k /\ v (U x) <= exp e) /\
        (!x. x IN X ==> C x IN ring_carrier k /\ v (C x) <= exp c) /\
        z IN ixprod (ixnums m) (ixpow X m)
        ==> v (abc_cost_marked_tensor k m U C z) <= exp(c + &m * e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `U:idx->A`; `C:idx->A`; `X:idx->bool`;
                 `i:num`; `y:idx`] ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `!j:num. j < m ==> ixapp {i:num | i < m} y j IN X`
  MP_TAC THENL [ASM_SMT_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA]; ALL_TAC] THEN
  SPEC_TAC(`ixapp {i:num | i < m} y`,`w:num->idx`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ({i:num | i < m} DELETE i)` ASSUME_TAC THENL
   [SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN {i:num | i < m} DELETE i
                    ==> (U:idx->A) ((w:num->idx) j) IN ring_carrier (k:A ring) /\
                        &0 <= (v:A->real) (U (w j)) /\
                        v (U (w j)) <= exp (e:real)`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(C:idx->A) ((w:num->idx) (i:num)) IN ring_carrier (k:A ring) /\
                &0 <= (v:A->real) (C (w i)) /\ v (C (w i)) <= exp (c:real)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_PRODUCT; ABSOLUTE_VALUE_RING_PRODUCT;
    REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `product ({i:num | i < m} DELETE i) (\j:num. exp e)` THEN
  CONJ_TAC THENL [MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CONST; CARD_DELETE; IN_ELIM_THM; CARD_NUMSEG_LT;
               FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[REAL_EXP_N; REAL_EXP_MONO_LE]);;

let ABC_COST_MARKED_TOOLS_BOT_SUM_CONST_LEMMA = prove
 (`!(J:B->bool) x.
        FINITE J
        ==> rh_bot_le (rh_bot_sum J (\i. x))
                      (SOME(&(CARD J) * rh_bot_unbot (&0) x))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `J:B->bool = {}` THENL
   [ASM_REWRITE_TAC[RH_BOT_SUM_CLAUSES; CARD_CLAUSES; REAL_MUL_LZERO;
                    RH_BOT_LE_REFL];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `x:real option` (cases "option")) THENL
   [ASM_SMT_TAC[RH_BOT_LE; RH_BOT_SUM_EQ_NONE];
    MP_TAC(ISPECL [`J:B->bool`; `\i:B. SOME(a:real)`; `\i:B. (a:real)`]
      RH_BOT_SUM_SOME) THEN
    ASM_SMT_TAC[SUM_CONST; rh_bot_unbot; RH_BOT_LE]]);;

let ABC_COST_MARKED_TOOLS_IXNUMS_LEMMA = prove
 (`Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]);;

let ABC_COST_MARKED_TOOLS_LOCAL_LEMMA = prove
 (`!(L:(S)layout) (M:S) m f.
        tr_tensor_layout_local
          (tr_tensor_layout_prod (tr_tensor_layout_atom M (ixnums 2)) L) L f
        ==> tr_tensor_layout_local (abc_cost_wave L M m)
              (tr_tensor_layout_pow L m)
              (\z. ixfun {j | j < m}
                     (\j. f (ixpair (if Ixn j = ixfst z then Ixn 1 else Ixn 0)
                                    (ixapp {j | j < m} (ixsnd z) j))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_layout_local; abc_cost_wave] THEN
  MAP_EVERY X_GEN_TAC [`s:S`; `z:idx`; `z':idx`] THEN
  SIMP_TAC[CONJUNCT2(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD); TR_TENSOR_LAYOUT_REL_POW;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> tr_tensor_layout_rel
              (tr_tensor_layout_prod (tr_tensor_layout_atom (M:S) (ixnums 2))
                                     (L:(S)layout)) s
              (ixpair (if Ixn j = ixfst z then Ixn 1 else Ixn 0)
                      (ixapp {j | j < m} (ixsnd z) j))
              (ixpair (if Ixn j = ixfst z' then Ixn 1 else Ixn 0)
                      (ixapp {j | j < m} (ixsnd z') j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_ATOM;
     TR_BASIC_FINITE_IXNUMS; ABC_COST_MARKED_TOOLS_IXNUMS_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> (f:idx->idx) (ixpair (if Ixn j = ixfst z then Ixn 1 else Ixn 0)
                    (ixapp {j | j < m} (ixsnd z) j)) IN tr_tensor_layout_fmt L /\
            f (ixpair (if Ixn j = ixfst z' then Ixn 1 else Ixn 0)
                      (ixapp {j | j < m} (ixsnd z') j)) IN tr_tensor_layout_fmt L /\
            tr_tensor_layout_rel (L:(S)layout) s
              (f (ixpair (if Ixn j = ixfst z then Ixn 1 else Ixn 0)
                         (ixapp {j | j < m} (ixsnd z) j)))
              (f (ixpair (if Ixn j = ixfst z' then Ixn 1 else Ixn 0)
                         (ixapp {j | j < m} (ixsnd z') j)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
               TR_BASIC_IXAPP_IXFUN]);;

let ABC_COST_MARKED_TENSOR_PRICE_LE = prove
 (`!(k:A ring) (H:plane_price) m L M TT U C f.
        rh_cold_price k H /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local
          (tr_tensor_layout_prod (tr_tensor_layout_atom M (ixnums 2)) L) L f /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x = TT (f (ixpair (Ixn 0) x))) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> C x = TT (f (ixpair (Ixn 1) x)))
        ==> rh_bot_le (H (abc_cost_wave L M m)
                         (abc_cost_marked_tensor k m U C))
                      (SOME(&m * rh_flex_price_real H L TT))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  TRANS_TAC RH_BOT_LE_TRANS `(H:plane_price)
    (tr_tensor_layout_pow L m) (tr_tensor_tpow k TT m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `rh_triv_av (k:A ring)`;
      `\z. ixfun {j:num | j < m}
             (\j. f
                    (ixpair (if Ixn j = ixfst z then Ixn 1 else Ixn 0)
                            (ixapp {j:num | j < m} (ixsnd z) j)))`] THEN
    ASM_SIMP_TAC[ABC_COST_MARKED_TOOLS_LOCAL_LEMMA; TR_TENSOR_TPOW_APPLY;
      RING_PRODUCT; ABC_COST_WAVE_FMT; TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`a:idx`; `w:idx`] THEN STRIP_TAC THEN
    REWRITE_TAC[abc_cost_marked_tensor; TR_BASIC_IXPAIR] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TPOW; ABC_COST_MARKED_TOOLS_BOT_SUM_CONST_LEMMA;
      FINITE_NUMSEG_LT; CARD_NUMSEG_LT; rh_flex_price_real]]);;
