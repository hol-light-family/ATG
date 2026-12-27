(* ========================================================================= *)
(* Entropy of readable labels (Corollary 4.1). Copy the label and use the    *)
(* direct sum law within each type class of words; summing over all type     *)
(* classes gives power superadditivity, and Jensen's inequality the entropy  *)
(* bound (RH_TENSOR_RATE_READER_ENTROPY); with the copy cost this is the     *)
(* copy law for all rate systems (RH_TENSOR_RATE_ENTROPY_COPY_LAW).          *)
(* (The numbers of statements are those of the preprint "Arithmetic tensor   *)
(* geometry" of OpenAI, edition of 11 December 2026.)                        *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_copy_law.ml,                              *)
(* Tensor/rh_tensor_rate_price_laws.ml, RH/rh_tensor_rate_copycost.ml).      *)
(* - The summand index set J and the label sites Ia with a:idx->S are finite *)
(*   sets of idx as in rh_tensor_rate_copy_law; the weights are w:idx->real; *)
(*   the logarithm to base 2 is rh_tensor_rate_logb2 (it is 0 at 0, so the   *)
(*   terms of mass zero vanish); that the object of (L, t j) is not zero is  *)
(*   stated with tr_schanuel_tensor_price_obj_zero k.                        *)
(* - RH_TENSOR_RATE_READER_ENTROPY is for prices                             *)
(*   (tr_schanuel_tensor_price_is_price k p) over an infinite field; the     *)
(*   label copy bound is not a hypothesis: the proof of                      *)
(*   RH_TENSOR_RATE_ENTROPY_UNIFORM cites the theorem                        *)
(*   RH_TENSOR_RATE_LABEL_COPY_BOUND (RH/rh_tensor_rate_copy_cost.ml,        *)
(*   which this file needs).                                                 *)
(* - RH_TENSOR_RATE_ENTROPY_COPY_LAW: the label copy bound is used for the   *)
(*   big field of RH_TENSOR_RATE_RATES_BIG (as in                            *)
(*   RH_TENSOR_RATE_RATES_COPY_COST) and is not a hypothesis either: the     *)
(*   theorem states rh_tensor_rate_copy_law (:A) (:S) outright.              *)
(* - Internal lemmas: RH_TENSOR_RATE_ENTROPY_PART, _SINGLE, _UNIFORM (with   *)
(*   _UNIFORM_GEN for index sets of any type) and _POWER (word type classes  *)
(*   and TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW); Jensen's inequality for exp is  *)
(*   RH_TENSOR_RATE_ENTROPY_JENSEN (REAL_CONVEX_ON_IMP_JENSEN for the convex *)
(*   function exp).                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_copycost.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "RH/rh_tensor_rate_copy_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_ENTROPY_PART = prove
 (`!(k:A ring) (L:(S)layout) (J:B->bool) (t:B->idx->A) s (J':B->bool).
        FINITE J /\ ~(J = {}) /\ J' SUBSET J /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        rh_tensor_rate_reads k J L t s
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x)))
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J' (\j. t j x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `J:B->bool`; `L:(S)layout`; `t:B->idx->A`; `s:S`]
    RH_TENSOR_RATE_READS_DECODE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:idx->B` STRIP_ASSUME_TAC) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_raw; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\x. ring_mul (k:A ring) (ring_sum k J (\j. (t:B->idx->A) j x))
                    (if (d:idx->B) x IN J' then ring_1 k else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_MUL THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `s:S` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:(S)layout`; `s:S`; `d:idx->B`;
                     `\j:B. if j IN J' then ring_1 (k:A ring) else ring_0 k`]
        TR_TENSOR_LAYOUT_AT_THEN_APPLY) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RING_0; RING_1]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_SUM; RING_SUM_SUPERSET; RING_SUM_EQ_0]);;

let RH_TENSOR_RATE_ENTROPY_SINGLE = prove
 (`!(k:A ring) (L:(S)layout) (J:B->bool) (t:B->idx->A) s j.
        FINITE J /\ j IN J /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        rh_tensor_rate_reads k J L t s
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x)))
              (tr_schanuel_tensor_price_raw_obj k (L,t j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `L:(S)layout`; `J:B->bool`; `t:B->idx->A`; `s:S`;
                 `{j:B}`] RH_TENSOR_RATE_ENTROPY_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  ASM_SIMP_TAC[RING_SUM_SING]);;

let RH_TENSOR_RATE_ENTROPY_STAMP_RHO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (Ib:idx->bool)
    (b:idx->S) J (u:idx->A) j.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Ib /\ FINITE J /\ j IN J /\
        (!x. x IN tr_tensor_layout_fmt L ==> u x IN ring_carrier k)
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J),
                  tr_tensor_tmul k u
                    (\y. if y = ixfun Ib (\i. j) then ring_1 k else ring_0 k))) =
            tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k (L,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ABBREV_TAC `H = tr_tensor_layout_shared (Ib:idx->bool) (b:idx->S) J` THEN
  ABBREV_TAC `v = \y. if y = ixfun (Ib:idx->bool) (\i. j:idx) then ring_1 (k:A ring)
                      else ring_0 k` THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) (L:(S)layout,u) /\
                tr_schanuel_tensor_price_raw k (H:(S)layout,v:idx->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,u:idx->A)`; `(H:(S)layout,v:idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_prod] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_MUL;
               TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  MATCH_MP_TAC(REAL_RING `y = &1 ==> x * y = x`) THEN
  SUBGOAL_THEN `~(tr_schanuel_tensor_price_raw_obj (k:A ring) (H:(S)layout,v:idx->A) =
                  tr_schanuel_tensor_price_obj_zero k)` ASSUME_TAC THENL
   [REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE] THEN
    EXISTS_TAC `ixfun (Ib:idx->bool) (\i. j:idx)` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF] THEN
  SUBGOAL_THEN `(p:(S)layout#(idx->A)->real)
                  (tr_schanuel_tensor_price_raw_obj k (H,v)) = &0`
    (fun th -> REWRITE_TAC[th; RPOW_0]) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "v" THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
  EXISTS_TAC `H:(S)layout` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_CONST THEN EXPAND_TAC "H" THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI]);;

let RH_TENSOR_RATE_ENTROPY_STAMP_READS = prove
 (`!(k:A ring) (L:(S)layout) (J:idx->bool) (t:idx->idx->A) (Ib:idx->bool)
    (b:idx->S) i.
        field k /\ FINITE Ib /\ FINITE J /\ i IN Ib /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k)
        ==> rh_tensor_rate_reads k J
              (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J))
              (\j. tr_tensor_tmul k (t j)
                     (\y. if y = ixfun Ib (\i. j) then ring_1 k else ring_0 k))
              (b i)`,
  ASM_SMT_TAC[rh_tensor_rate_reads; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
    TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; RING_MUL_RZERO;
    TR_BASIC_IXAPP_IXFUN]);;

let RH_TENSOR_RATE_ENTROPY_STAMP_SUPP = prove
 (`!(L:(S)layout) (Ib:idx->bool) (b:idx->S) J.
        FINITE Ib /\ FINITE J /\ tr_tensor_layout_supp L SUBSET IMAGE b Ib
        ==> tr_tensor_layout_supp
              (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J)) SUBSET
            IMAGE b Ib`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED]);;

let RH_TENSOR_RATE_ENTROPY_IMAGE_IXCASE = prove
 (`!X Y (g:idx->S) h. IMAGE (ixcase g h) (ixsum X Y) = IMAGE g X UNION IMAGE h Y`,
  MATCH_ACCEPT_TAC RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE);;

let RH_TENSOR_RATE_ENTROPY_UNIFORM = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
    (t:idx->idx->A) (Ia:idx->bool) (a:idx->S).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i)) /\
        &0 < tr_schanuel_tensor_price_price_width k p Ia a /\
        (!i j. i IN J /\ j IN J
               ==> tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t i)) =
                   tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))
        ==> sum J (\j. tr_schanuel_tensor_price_price_rho k p
                         (tr_schanuel_tensor_price_raw_obj k (L,t j)) rpow
                       inv(tr_schanuel_tensor_price_price_width k p Ia a)) <=
            tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k J (\j. t j x))) rpow
            inv(tr_schanuel_tensor_price_price_width k p Ia a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "eq") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN `?j0:idx. j0 IN J` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC `W = tr_schanuel_tensor_price_price_width (k:A ring)
                    (p:(S)layout#(idx->A)->real) Ia (a:idx->S)` THEN
  ABBREV_TAC `x0 = tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (L:(S)layout,(t:idx->idx->A) j0)` THEN
  ABBREV_TAC `Tt = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (L:(S)layout,\x. ring_sum k J (\j. (t:idx->idx->A) j x))` THEN
  SUBGOAL_THEN
   `sum J (\j. tr_schanuel_tensor_price_price_rho (k:A ring)
                 (p:(S)layout#(idx->A)->real)
                 (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j)) rpow inv W) =
    &(CARD (J:idx->bool)) * tr_schanuel_tensor_price_price_rho k p x0 rpow inv W`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_CONST; SUM_EQ]; ALL_TAC] THEN
  ASM_CASES_TAC `(x0:(S)layout#(idx->A)) = tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; RPOW_ZERO; REAL_INV_EQ_0;
                 REAL_LT_IMP_NZ; REAL_MUL_RZERO; RPOW_POS_LE;
                 TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i0:idx. i0 IN Ia` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Tt:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj (k:A ring) /\
    (x0:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_res k Tt x0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Tt"; "x0"] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
      MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_SINGLE THEN
      EXISTS_TAC `(a:idx->S) i0` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(S)layout#(idx->A)->real) x0 + W * tr_tensor_bits (J:idx->bool) <= p Tt`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_RPOW; REAL_ARITH `&0 <= &2`;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; GSYM TR_TENSOR_RPOW_BITS;
      GSYM(MATCH_MP RPOW_ADD (REAL_ARITH `&0 < &2`))] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_bits (J:idx->bool) + (p:(S)layout#(idx->A)->real) x0 * inv W =
                  (p x0 + W * tr_tensor_bits J) * inv W` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < W` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]] THEN
  MP_TAC(ISPEC `tr_tensor_layout_supp (L:(S)layout)` RH_TENSOR_RATE_ENTROPY_ENUM) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP] THEN
  DISCH_THEN(X_CHOOSE_THEN `IS:idx->bool` (X_CHOOSE_THEN `eS:idx->S`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `FINITE (ixsum (Ia:idx->bool) IS) /\ ~(ixsum Ia IS = {}) /\
    IMAGE (ixcase (a:idx->S) eS) (ixsum Ia IS) =
    IMAGE a Ia UNION tr_tensor_layout_supp (L:(S)layout)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_TENSOR_RATE_ENTROPY_IMAGE_IXCASE;
      GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ixinl i0` THEN
    ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ABBREV_TAC `Ib = ixsum (Ia:idx->bool) IS` THEN
  ABBREV_TAC `b = ixcase (a:idx->S) eS` THEN
  ABBREV_TAC `Wb = tr_schanuel_tensor_price_price_width (k:A ring)
                     (p:(S)layout#(idx->A)->real) Ib (b:idx->S)` THEN
  SUBGOAL_THEN `W <= Wb /\
                tr_schanuel_tensor_price_price_width (k:A ring)
                  (p:(S)layout#(idx->A)->real) (ixsum Ia Ib) (ixcase a b) = Wb`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "Wb"] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO];
      REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO; TR_BASIC_FINITE_IXSUM;
        RH_TENSOR_RATE_ENTROPY_IMAGE_IXCASE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Wb` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < W` THEN UNDISCH_TAC `W <= Wb` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (L:(S)layout) SUBSET IMAGE (b:idx->S) Ib`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ob = tr_schanuel_tensor_price_raw_obj (k:A ring)
           (tr_tensor_layout_prod (L:(S)layout)
              (tr_tensor_layout_shared (Ib:idx->bool) (b:idx->S) J),
            \x. ring_sum k J
                  (\j. tr_tensor_tmul k ((t:idx->idx->A) j)
                         (\y. if y = ixfun Ib (\i. j) then ring_1 k else ring_0 k) x))` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `Ib:idx->bool`; `b:idx->S`;
                 `J:idx->bool`;
                 `tr_tensor_layout_prod (L:(S)layout)
                    (tr_tensor_layout_shared (Ib:idx->bool) (b:idx->S) J)`;
                 `\j. tr_tensor_tmul (k:A ring) ((t:idx->idx->A) j)
                        (\y. if y = ixfun (Ib:idx->bool) (\i. j) then ring_1 k
                             else ring_0 k)`]
    RH_TENSOR_RATE_FULL_DIRECT) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_ENTROPY_STAMP_SUPP; RH_TENSOR_RATE_ENTROPY_STAMP_READS] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IN_IXPROD; TR_TENSOR_TMUL_APPLY;
      RING_MUL; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_tensor_rate_soft_eq] THEN
  SUBGOAL_THEN
   `sum J (\j. tr_schanuel_tensor_price_price_rho (k:A ring)
                 (p:(S)layout#(idx->A)->real)
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_tensor_layout_prod (L:(S)layout)
                       (tr_tensor_layout_shared (Ib:idx->bool) (b:idx->S) J),
                     tr_tensor_tmul k ((t:idx->idx->A) j)
                       (\y. if y = ixfun Ib (\i. j) then ring_1 k else ring_0 k)))
               rpow inv Wb) =
    &(CARD (J:idx->bool)) * tr_schanuel_tensor_price_price_rho k p x0 rpow inv Wb`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_CONST] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_ENTROPY_STAMP_RHO] THEN
    EXPAND_TAC "x0" THEN USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_RPOW; REAL_ARITH `&0 <= &2`;
    GSYM TR_TENSOR_RPOW_BITS; GSYM(MATCH_MP RPOW_ADD (REAL_ARITH `&0 < &2`))] THEN
  DISCH_THEN(LABEL_TAC "rho") THEN
  SUBGOAL_THEN `~((ob:(S)layout#(idx->A)) = tr_schanuel_tensor_price_obj_zero k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; RPOW_ZERO; REAL_INV_EQ_0;
     RPOW_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(S)layout#(idx->A)->real) ob = Wb * tr_tensor_bits (J:idx->bool) + p x0`
  ASSUME_TAC THENL
   [REMOVE_THEN "rho" MP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_RPOW;
                 REAL_ARITH `&0 <= &2`; RPOW_INJ; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `~(&2 = &1)`] THEN
    UNDISCH_TAC `&0 < Wb` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(REWRITE_RULE[rh_tensor_rate_label_copy_bound;
    rh_tensor_rate_label_copy_bound_copy] RH_TENSOR_RATE_LABEL_COPY_BOUND)) THEN
  ASM_SMT_TAC[rh_tensor_rate_stamp]);;

let RH_TENSOR_RATE_ENTROPY_UNIFORM_GEN = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:B->bool)
    (t:B->idx->A) (Ia:idx->bool) (a:idx->S).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i)) /\
        &0 < tr_schanuel_tensor_price_price_width k p Ia a /\
        (!i j. i IN J /\ j IN J
               ==> tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t i)) =
                   tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t j)))
        ==> sum J (\j. tr_schanuel_tensor_price_price_rho k p
                         (tr_schanuel_tensor_price_raw_obj k (L,t j)) rpow
                       inv(tr_schanuel_tensor_price_price_width k p Ia a)) <=
            tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k J (\j. t j x))) rpow
            inv(tr_schanuel_tensor_price_price_width k p Ia a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(LABEL_TAC "eq") THEN
  MP_TAC(ISPEC `J:B->bool` RH_TENSOR_RATE_ENTROPY_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:idx->bool` (X_CHOOSE_THEN `e:idx->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC)))) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP SUM_IMAGE th;
                                    MATCH_MP RING_SUM_IMAGE th; o_DEF]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `L:(S)layout`;
                 `J0:idx->bool`; `\i:idx. (t:B->idx->A) (e i)`; `Ia:idx->bool`;
                 `a:idx->S`] RH_TENSOR_RATE_ENTROPY_UNIFORM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2]) THEN
  ASM_SMT_TAC[FUN_IN_IMAGE; rh_tensor_rate_reads]);;

let RH_TENSOR_RATE_ENTROPY_WORDS_READS = prove
 (`!(k:A ring) (L:(S)layout) (J:idx->bool) (t:idx->idx->A) s n
    (D:(num->idx)->bool).
        field k /\ D SUBSET cartesian_product {j | j < n} (\j. J) /\
        rh_tensor_rate_reads k J L t s
        ==> rh_tensor_rate_reads k D (tr_tensor_layout_pow L n)
              (\g. tr_tensor_tpi k {j | j < n} (\j. t (g j))) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_reads] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`g1:num->idx`; `g2:num->idx`; `y:idx`; `z:idx`] THEN
  ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; TR_TENSOR_LAYOUT_REL_POW; FIELD_PRODUCT_EQ_0;
    FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS; IN_CARTESIAN_PRODUCT]);;

let RH_TENSOR_RATE_ENTROPY_WORD_RHO = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
    (t:idx->idx->A) n g.
        tr_schanuel_tensor_price_is_price k p /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        g IN cartesian_product {j | j < n} (\j. J)
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,
                  tr_tensor_tpi k {j | j < n} (\j. t (g j)))) =
            product {j | j < n}
              (\j. tr_schanuel_tensor_price_price_rho k p
                     (tr_schanuel_tensor_price_raw_obj k (L,t (g j))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`;
                 `\j:num. (L:(S)layout,(t:idx->idx->A) (g j))`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_PI_OBJ) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_pi; FINITE_NUMSEG_LT;
              GSYM tr_tensor_layout_pow; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_PROD; FINITE_NUMSEG_LT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; IN_CARTESIAN_PRODUCT]);;

let RH_TENSOR_RATE_ENTROPY_WORD_EQ = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (t:idx->idx->A) n
    (f:num->idx) g.
        tr_schanuel_tensor_price_is_price k p /\
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,
                  tr_tensor_tpi k {j | j < n} (\j. t (f j)))) =
            tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_pow L n,
                  tr_tensor_tpi k {j | j < n} (\j. t (g j))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    tr_schanuel_tensor_price_raw; TR_TENSOR_TPI_APPLY; RING_PRODUCT;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_LABELS_RES_WORD_TYPE]);;

let RH_TENSOR_RATE_ENTROPY_POW_SUM = prove
 (`!(k:A ring) (L:(S)layout) (J:idx->bool) (t:idx->idx->A) n.
        FINITE J /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k)
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_tensor_layout_pow L n,
               \y. ring_sum k (cartesian_product {j | j < n} (\j. J))
                     (\g. tr_tensor_tpi k {j | j < n} (\j. t (g j)) y)) =
            tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x))) n`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ; tr_schanuel_tensor_price_raw; RING_SUM;
    tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi;
    GSYM tr_tensor_layout_pow] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_TENSOR_TPI_APPLY] THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < n}`; `\j:num. (J:idx->bool)`;
                 `\(i:num) (j:idx). (t:idx->idx->A) j (ixapp {j:num | j < n} y i)`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; TR_TENSOR_PRICE_POWER_IXPOW_APP; TR_TENSOR_LAYOUT_REL_POW]);;

let RH_TENSOR_RATE_ENTROPY_POW_REAL_SUM = prove
 (`!(J:idx->bool) (r:idx->real) n.
        FINITE J
        ==> sum J r pow n =
            sum (cartesian_product {j | j < n} (\j. J))
              (\g. product {j | j < n} (\i. r (g i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `{j:num | j < n}`; `\j:num. (J:idx->bool)`;
                 `\(i:num) (j:idx). (r:idx->real) j`]
    RING_SUM_PRODUCT_CARTESIAN_PRODUCT) THEN
  ASM_REWRITE_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV;
                  FINITE_NUMSEG_LT; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let RH_TENSOR_RATE_ENTROPY_POWER = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
    (t:idx->idx->A) (Ia:idx->bool) (a:idx->S).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i)) /\
        &0 < tr_schanuel_tensor_price_price_width k p Ia a
        ==> sum J (\j. tr_schanuel_tensor_price_price_rho k p
                         (tr_schanuel_tensor_price_raw_obj k (L,t j)) rpow
                       inv(tr_schanuel_tensor_price_price_width k p Ia a)) <=
            tr_schanuel_tensor_price_price_rho k p
              (tr_schanuel_tensor_price_raw_obj k
                 (L,\x. ring_sum k J (\j. t j x))) rpow
            inv(tr_schanuel_tensor_price_price_width k p Ia a)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN `?i0:idx. i0 IN Ia` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ABBREV_TAC `W = tr_schanuel_tensor_price_price_width (k:A ring)
                    (p:(S)layout#(idx->A)->real) Ia (a:idx->S)` THEN
  ABBREV_TAC `Tt = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (L:(S)layout,\x. ring_sum k J (\j. (t:idx->idx->A) j x))` THEN
  SUBGOAL_THEN `(Tt:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> tr_schanuel_tensor_price_raw_obj (k:A ring) (L:(S)layout,(t:idx->idx->A) j) IN
            tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_obj_res k Tt (tr_schanuel_tensor_price_raw_obj k (L,t j))`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
      EXPAND_TAC "Tt" THEN MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_SINGLE THEN
      EXISTS_TAC `(a:idx->S) i0` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(Tt:(S)layout#(idx->A)) = tr_schanuel_tensor_price_obj_zero k` THENL
   [ASM_SMT_TAC[SUM_EQ_0;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; RPOW_ZERO;
       REAL_INV_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `J:idx->bool` TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW) THEN
  EXISTS_TAC `&1` THEN
  ASM_SIMP_TAC[RPOW_POS_LE; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO; REAL_POS] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[REAL_MUL_LID] THEN
  SUBGOAL_THEN
   `FINITE (cartesian_product {j:num | j < n} (\j. J:idx->bool)) /\
    FINITE {a:idx->num | !i. if i IN J then a i <= n else a i = 0} /\
    ~({a:idx->num | !i. if i IN J then a i <= n else a i = 0} = {}) /\
    IMAGE (tr_tensor_word_type n) (cartesian_product {j:num | j < n} (\j. J:idx->bool))
      SUBSET {a:idx->num | !i. if i IN J then a i <= n else a i = 0}`
  (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "img")))) THENL
   [MP_TAC(ISPECL [`J:idx->bool`; `n:num`] TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT; SUBSET;
      FORALL_IN_IMAGE; TR_TENSOR_FLAT_PROFILE_WORD_TYPE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. tr_schanuel_tensor_price_price_rho (k:A ring)
                 (p:(S)layout#(idx->A)->real)
                 (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j)) rpow inv W)
      pow n =
    sum (cartesian_product {j:num | j < n} (\j. J:idx->bool))
      (\g. tr_schanuel_tensor_price_price_rho k p
             (tr_schanuel_tensor_price_raw_obj k
                (tr_tensor_layout_pow L n,
                 tr_tensor_tpi k {j | j < n} (\j. t (g j)))) rpow inv W)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_ENTROPY_POW_REAL_SUM] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `g:num->idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RH_TENSOR_RATE_ENTROPY_WORD_RHO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RPOW_PRODUCT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  USE_THEN "fin" (fun fin -> USE_THEN "img" (fun img ->
    GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP SUM_GROUP (CONJ fin img))])) THEN
  TRANS_TAC REAL_LE_TRANS `sum {a:idx->num | !i. if i IN J then a i <= n else a i = 0} (\d.
    (tr_schanuel_tensor_price_price_rho (k:A ring) (p:(S)layout#(idx->A)->real) Tt rpow inv W)
    pow n)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUM_CONST; TR_TENSOR_RPOW_BITS] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:idx->num` THEN DISCH_TAC THEN
  ABBREV_TAC `D = {x | x IN cartesian_product {j:num | j < n} (\j. J:idx->bool) /\
                       tr_tensor_word_type n x = (d:idx->num)}` THEN
  SUBGOAL_THEN
   `(D:(num->idx)->bool) SUBSET cartesian_product {j:num | j < n} (\j. J:idx->bool) /\
    FINITE D`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN CONJ_TAC THENL
     [SET_TAC[]; MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `D:(num->idx)->bool = {}` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES] THEN MATCH_MP_TAC REAL_POW_LE THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_rho (k:A ring)
    (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k (tr_tensor_layout_pow
    (L:(S)layout) n, \y. ring_sum k D (\g. tr_tensor_tpi k {j | j < n} (\j. (t:idx->idx->A) (g
    j)) y))) rpow inv W` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`;
                   `tr_tensor_layout_pow (L:(S)layout) n`; `D:(num->idx)->bool`;
                   `\g:num->idx. tr_tensor_tpi (k:A ring) {j:num | j < n}
                                   (\j. (t:idx->idx->A) (g j))`;
                   `Ia:idx->bool`; `a:idx->S`] RH_TENSOR_RATE_ENTROPY_UNIFORM_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT];
      X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_WORDS_READS THEN
      EXISTS_TAC `J:idx->bool` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g1:num->idx`; `g2:num->idx`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_WORD_EQ THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(g1:num->idx) IN D` THEN UNDISCH_TAC `(g2:num->idx) IN D` THEN
      EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    TRANS_TAC REAL_LE_TRANS `tr_schanuel_tensor_price_price_rho (k:A ring)
      (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k (tr_tensor_layout_pow
      (L:(S)layout) n, \y. ring_sum k (cartesian_product {j:num | j < n} (\j. J:idx->bool)) (\g.
      tr_tensor_tpi k {j | j < n} (\j. (t:idx->idx->A) (g j)) y))) rpow inv W` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO;
        REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_RES THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
                   RING_SUM] THEN
      MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_PART THEN EXISTS_TAC `(a:idx->S) i0` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT];
        REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_WORDS_READS THEN
        EXISTS_TAC `J:idx->bool` THEN ASM_SIMP_TAC[SUBSET_REFL]];
      ASM_SIMP_TAC[RH_TENSOR_RATE_ENTROPY_POW_SUM] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF;
                   TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
                   TR_SCHANUEL_TENSOR_PRICE_PRICE_POW; RPOW_RPOW;
                   REAL_ARITH `&0 <= &2`; GSYM RPOW_POW] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC]]);;

let RH_TENSOR_RATE_ENTROPY_JENSEN = prove
 (`!(J:B->bool) (w:B->real) r.
        FINITE J /\ (!j. j IN J ==> &0 <= w j) /\ sum J w = &1
        ==> exp(sum J (\j. w j * r j)) <= sum J (\j. w j * exp(r j))`,
  ASM_SMT_TAC[REAL_CONVEX_ON_IMP_JENSEN; REAL_CONVEX_ON_EXP; IS_REALINTERVAL_UNIV]);;

let RH_TENSOR_RATE_READER_ENTROPY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (L:(S)layout) (J:idx->bool)
    (t:idx->idx->A) (Ia:idx->bool) (a:idx->S) (w:idx->real).
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE J /\ ~(J = {}) /\ FINITE Ia /\ ~(Ia = {}) /\
        (!j x. j IN J /\ x IN tr_tensor_layout_fmt L ==> t j x IN ring_carrier k) /\
        (!i. i IN Ia ==> rh_tensor_rate_reads k J L t (a i)) /\
        (!j. j IN J ==> &0 <= w j) /\ sum J w = &1 /\
        (!j. j IN J /\ &0 < w j
             ==> ~(tr_schanuel_tensor_price_raw_obj k (L,t j) =
                   tr_schanuel_tensor_price_obj_zero k))
        ==> tr_schanuel_tensor_price_price_width k p Ia a *
            --(sum J (\j. w j * rh_tensor_rate_logb2 (w j))) +
            sum J (\j. w j * p (tr_schanuel_tensor_price_raw_obj k (L,t j)))
            <= p (tr_schanuel_tensor_price_raw_obj k
                    (L,\x. ring_sum k J (\j. t j x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?i0:idx. i0 IN Ia` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= tr_schanuel_tensor_price_price_width (k:A ring)
                  (p:(S)layout#(idx->A)->real) Ia (a:idx->S)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> tr_schanuel_tensor_price_raw_obj (k:A ring) (L:(S)layout,(t:idx->idx->A) j) IN
            tr_schanuel_tensor_price_obj k /\
            (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k (L,t j)) <=
            p (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_sum k J (\j. t j x)))`
  (LABEL_TAC "res") THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_RES THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
                 RING_SUM] THEN
    MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_SINGLE THEN
    EXISTS_TAC `(a:idx->S) i0` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `W = tr_schanuel_tensor_price_price_width (k:A ring)
                    (p:(S)layout#(idx->A)->real) Ia (a:idx->S)` THEN
  ABBREV_TAC `Tt = tr_schanuel_tensor_price_raw_obj (k:A ring)
                    (L:(S)layout,\x. ring_sum k J (\j. (t:idx->idx->A) j x))` THEN
  ASM_CASES_TAC `W = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum J (\j:idx. w j * (p:(S)layout#(idx->A)->real) Tt)` THEN ASM_SIMP_TAC[SUM_LE;
      REAL_LE_LMUL; SUM_RMUL; REAL_MUL_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < W` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_ENTROPY_POWER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `c = log(&2) * inv W` THEN
  ASSUME_TAC(CONJUNCT1 TR_TENSOR_BITS_LEMMA) THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(S)layout#(idx->A). ~(x = tr_schanuel_tensor_price_obj_zero (k:A ring))
        ==> tr_schanuel_tensor_price_price_rho k (p:(S)layout#(idx->A)->real) x rpow
            inv W = exp(p x * c)`
  (LABEL_TAC "eq") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_OF; RPOW_RPOW; rpow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. w j * ((p:(S)layout#(idx->A)->real)
                        (tr_schanuel_tensor_price_raw_obj (k:A ring)
                           (L,(t:idx->idx->A) j)) * c - lib_rlog (w j))) <=
    p Tt * c`
  (LABEL_TAC "main") THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN
    TRANS_TAC REAL_LE_TRANS `sum J (\j. w j * exp((p:(S)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_raw_obj (k:A ring) (L,(t:idx->idx->A) j)) * c - lib_rlog (w
      j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_TENSOR_RATE_ENTROPY_JENSEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `sum J (\j. tr_schanuel_tensor_price_price_rho (k:A ring)
      (p:(S)layout#(idx->A)->real) (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j))
      rpow inv W)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_LE; RPOW_POS_LE;
       TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG_RHO; REAL_LT_LE; REAL_EXP_SUB; LIB_RLOG_POS;
       EXP_LOG; REAL_DIV_LMUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RHO_ZERO; RPOW_ZERO; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (J:idx->bool) (\j. (w:idx->real) j * rh_tensor_rate_logb2 (w j)) =
    sum J (\j. w j * lib_rlog (w j)) * inv(log(&2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_logb2; real_div; REAL_MUL_ASSOC; SUM_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\j. w j * ((p:(S)layout#(idx->A)->real)
                        (tr_schanuel_tensor_price_raw_obj (k:A ring)
                           (L,(t:idx->idx->A) j)) * c - lib_rlog (w j))) =
    c * sum J (\j. w j * p (tr_schanuel_tensor_price_raw_obj k (L,t j))) -
    sum J (\j. w j * lib_rlog (w j))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SMT_TAC[SUM_LMUL; SUM_SUB; SUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "main" (MATCH_MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> x = a ==> x <= b`)) THEN
  EXPAND_TAC "c" THEN
  UNDISCH_TAC `&0 < W` THEN UNDISCH_TAC `&0 < log(&2)` THEN CONV_TAC REAL_FIELD);;

let RH_TENSOR_RATE_ENTROPY_COPY_LAW = prove
 (`rh_tensor_rate_copy_law (:A) (:S)`,
  REWRITE_TAC[rh_tensor_rate_copy_law] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_TENSOR_RATE_RATES_COPY_COST];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx->real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_RATES_BIG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(((real->num)->A)#((real->num)->A)->bool) ring`
    (X_CHOOSE_THEN `sg:A->(((real->num)->A)#((real->num)->A)->bool)`
      (X_CHOOSE_THEN `q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real`
        STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_DISTANCE_LIFT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `sum J (\j. w j * (p:(S)layout#(idx->A)->real)
                       (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j))) =
    sum J (\j. w j *
      (q:(S)layout#(idx->(((real->num)->A)#((real->num)->A)->bool))->real)
        (tr_schanuel_tensor_price_raw_obj l (L,\x. sg (t j x))))`
  SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_TENSOR_RATE_READER_ENTROPY o lhand o snd) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE; rh_tensor_rate_reads;
    RING_HOMOMORPHISM_0]);;
