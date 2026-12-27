(* ========================================================================= *)
(* The cost of copying readable labels. Readable labels are decoded          *)
(* site-locally (RH_TENSOR_RATE_COPY_MASK_EXTRACT); affine errors are        *)
(* removed by tensor powers (RH_TENSOR_RATE_COPY_MASK_HOMOGENIZE); copying   *)
(* a readable label to a family of sites b costs at most the increase of     *)
(* width per bit of the label (RH_TENSOR_RATE_COPY_MASK_MANY), whence the    *)
(* label copy bound (RH_TENSOR_RATE_LABEL_COPY_BOUND).                       *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_copy_mask.ml,                                 *)
(* Tensor/rh_tensor_rate_price_laws.ml).                                     *)
(* - RH_TENSOR_RATE_COPY_MASK_EXTRACT: J (nonempty) is an index set of any   *)
(*   type, P:idx->B->bool is a predicate and r maps the format into J.       *)
(* - RH_TENSOR_RATE_COPY_MASK_MANY: Ia, Ib are finite sets of idx with site  *)
(*   maps a, b (together ixcase a b on ixsum Ia Ib); the label alphabet J    *)
(*   is a finite nonempty set of idx and j maps the format of L into J; the  *)
(*   copy has the layout tr_tensor_layout_prod L (tr_tensor_layout_shared    *)
(*   Ib b J) and the tensor with the value t x if every entry of w is j x,   *)
(*   else 0, on the codes z = ixpair x w (w in ixpi Ib (\i. J)); the         *)
(*   objects are taken with rh_tensor_rate_copy_lot.                         *)
(* - RH_TENSOR_RATE_LABEL_COPY_BOUND states rh_tensor_rate_label_copy_bound  *)
(*   (:A) (:S), for all types A, S.                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_copy_mask.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_COPY_MASK_EXTRACT = prove
 (`!(L:(S)layout) a (J:B->bool) (P:idx->B->bool).
        ~(J = {}) /\
        (!x y i j. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
                   i IN J /\ j IN J /\ P x i /\ P y j /\ tr_tensor_layout_rel L a x y
                   ==> i = j)
        ==> ?r. (!x. x IN tr_tensor_layout_fmt L ==> r x IN J) /\
                tr_tensor_layout_at L a r /\
                !x j. x IN tr_tensor_layout_fmt L /\ j IN J /\ P x j ==> r x = j`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = \(x:idx) (j:B). ?y. y IN tr_tensor_layout_fmt (L:(S)layout) /\
                                      tr_tensor_layout_rel L a x y /\ j IN J /\ P y j` THEN
  EXISTS_TAC `\x:idx. if ?j. (Q:idx->B->bool) x j then @j. Q x j else @j:B. j IN J` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[tr_tensor_layout_at] THEN MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(Q:idx->B->bool) x = Q x'` (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "Q" THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_SYMM;
      TR_TENSOR_LAYOUT_TRANS];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REFL]]);;

let RH_TENSOR_RATE_COPY_MASK_HOMOGENIZE = prove
 (`!c x y. (!e. &0 < e ==> ?d. !n. &n * x <= &n * (y + e * c) + d) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `e = (x - y) / (&2 * (abs c + &1))` THEN
  SUBGOAL_THEN `e * (&2 * (abs c + &1)) = x - y /\ &0 < e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * c < x - y` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LMUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  SUBGOAL_THEN `&0 < x - y - e * c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `d / (x - y - e * c) + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `d < &n * (x - y - e * c)` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let RH_TENSOR_RATE_COPY_COST_VALUES = prove
 (`!(k:A ring) (Ia:idx->bool) (Ib:idx->bool) (J:idx->bool) (L:(S)layout) (t:idx->A)
    (j:idx->idx) (r:idx->idx->idx) (P:idx->bool) n (X:num->idx) (G:num->idx) u.
        FINITE Ia /\ FINITE Ib /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> j x IN J) /\
        (!i x. i IN Ia /\ x IN tr_tensor_layout_fmt L /\ ~(t x = ring_0 k) ==> r i x = j x) /\
        (!rr g u. rr IN ixpow J n /\ (!kk. kk IN Ib ==> g kk IN ixpow J n) /\
                  (!i. i IN Ia ==> u i IN ixpow J n)
                  ==> (P (ixpair (ixfun Ia (\i. rr)) (ixpair (ixfun Ib g) (ixfun Ia u))) <=>
                       (!kk. kk IN Ib ==> g kk = rr) /\
                       (!i i'. i IN Ia /\ i' IN Ia ==> u i = u i'))) /\
        u IN ixpi Ia (\i. ixpow J n) /\
        (!d. d < n ==> X d IN tr_tensor_layout_fmt L /\
                       (!kk. kk IN Ib ==> ixapp Ib (G d) kk IN J))
        ==> ring_mul k
              (ring_product k {i | i < n}
                 (\d. if !kk. kk IN Ib ==> ixapp Ib (G d) kk = j (X d)
                      then t (X d) else ring_0 k))
              (tr_tensor_shared k Ia u) =
            ring_mul k (ring_product k {i | i < n} (\d. t (X d)))
              (if P (ixpair (ixfun Ia (\i. ixfun {d | d < n} (\d. r i (X d))))
                       (ixpair (ixfun Ib (\kk. ixfun {d | d < n} (\d. ixapp Ib (G d) kk)))
                               u))
               then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product k {i | i < n}
      (\d. if !kk. kk IN (Ib:idx->bool) ==> ixapp Ib ((G:num->idx) d) kk = (j:idx->idx) ((X:num->idx) d)
           then (t:idx->A) (X d) else ring_0 k) =
    if !kk. kk IN Ib ==> !d. d < n ==> ixapp Ib (G d) kk = j (X d)
    then ring_product k {i | i < n} (\d. t (X d)) else ring_0 k`
  SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `kk:idx` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
      MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `d:num` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_product k {i | i < n} (\d. (t:idx->A) ((X:num->idx) d)) = ring_0 k` THENL
   [ASM_SIMP_TAC[COND_ID; RING_MUL_LZERO; TR_TENSOR_LAYOUT_COND_01; tr_tensor_shared];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d < n ==> ~((t:idx->A) ((X:num->idx) d) = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_ZERO; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ixfun Ia (\i. ixfun {d | d < n} (\d. (r:idx->idx->idx) i ((X:num->idx) d))) =
    ixfun Ia (\i. ixfun {d | d < n} (\d. (j:idx->idx) (X d)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:idx) = ixfun (Ia:idx->bool) (ixapp Ia u)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_IXAPP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ixfun {d | d < n} (\d. (j:idx->idx) ((X:num->idx) d))`;
    `\kk:idx. ixfun {d | d < n} (\d. ixapp (Ib:idx->bool) ((G:num->idx) d) kk)`;
    `ixapp (Ia:idx->bool) (u:idx)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
      TR_BASIC_IXAPP_IN_IXPI];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_SHARED_APPLY; TR_BASIC_IXFUN_EQ;
               FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_PRODUCT; RING_1; RING_0]);;

let RH_TENSOR_RATE_COPY_COST_GET = prove
 (`!(k:A ring) (Ia:idx->bool) (a:idx->S) (Ib:idx->bool) (b:idx->S) (L:(S)layout)
    (t:idx->A) (J:idx->bool) (j:idx->idx) (r:idx->idx->idx) (P:idx->bool) n.
        FINITE Ia /\ FINITE Ib /\ FINITE J /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> j x IN J) /\
        (!i x. i IN Ia /\ x IN tr_tensor_layout_fmt L ==> r i x IN J) /\
        (!i. i IN Ia ==> tr_tensor_layout_at L (a i) (r i)) /\
        (!i x. i IN Ia /\ x IN tr_tensor_layout_fmt L /\ ~(t x = ring_0 k) ==> r i x = j x) /\
        (!rr g u. rr IN ixpow J n /\ (!kk. kk IN Ib ==> g kk IN ixpow J n) /\
                  (!i. i IN Ia ==> u i IN ixpow J n)
                  ==> (P (ixpair (ixfun Ia (\i. rr)) (ixpair (ixfun Ib g) (ixfun Ia u))) <=>
                       (!kk. kk IN Ib ==> g kk = rr) /\
                       (!i i'. i IN Ia /\ i' IN Ia ==> u i = u i')))
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_obj_pow k (rh_tensor_rate_copy_lot k L t) n)
                 (rh_tensor_rate_copy_lot k
                    (rh_tensor_rate_copy_mask_sites Ia a Ib b (ixpow J n))
                    (\x. if P x then ring_1 k else ring_0 k)))
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_obj_pow k
                    (rh_tensor_rate_copy_lot k
                       (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J))
                       (\z. if !kk. kk IN Ib ==> ixapp Ib (ixsnd z) kk = j (ixfst z)
                            then t (ixfst z) else ring_0 k)) n)
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label k Ia a (ixpow J n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_label; GSYM rh_tensor_rate_copy_lot] THEN
  SUBGOAL_THEN
   `(!z. z IN tr_tensor_layout_fmt
           (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared Ib (b:idx->S) J))
         ==> (if !kk. kk IN (Ib:idx->bool) ==> ixapp Ib (ixsnd z) kk = (j:idx->idx) (ixfst z)
              then (t:idx->A) (ixfst z) else ring_0 k) IN ring_carrier k) /\
    (!x. tr_tensor_shared (k:A ring) (Ia:idx->bool) x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_shared; TR_TENSOR_LAYOUT_COND_01] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_COPY_LOT_POWER; GSYM RH_TENSOR_RATE_COPY_LOT_PROD;
               TR_TENSOR_TPOW_APPLY; RING_PRODUCT; TR_TENSOR_LAYOUT_COND_01] THEN
  SUBGOAL_THEN
   `!u d. u IN ixpow (ixprod (tr_tensor_layout_fmt (L:(S)layout))
                             (ixpi (Ib:idx->bool) (\i. (J:idx->bool)))) n /\ d < n
          ==> ixfst (ixapp {i | i < n} u d) IN tr_tensor_layout_fmt L /\
              (!kk. kk IN Ib ==> ixapp Ib (ixsnd (ixapp {i | i < n} u d)) kk IN J)`
  (LABEL_TAC "word") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PRICE_POWER_IXPOW_APP) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND; TR_TENSOR_FLAT_PROFILE_IXAPP_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_RES_PULL THEN
  EXISTS_TAC `\z. ixpair (ixfun {d | (d:num) < n} (\d. ixfst (ixapp {d | (d:num) < n} (ixfst z) d)))
                  (ixpair (ixfun (Ia:idx->bool) (\i. ixfun {d | (d:num) < n}
                              (\d. (r:idx->idx->idx) i (ixfst (ixapp {d | (d:num) < n} (ixfst z) d)))))
                          (ixpair (ixfun (Ib:idx->bool) (\kk. ixfun {d | (d:num) < n}
                                      (\d. ixapp Ib (ixsnd (ixapp {d | (d:num) < n} (ixfst z) d)) kk)))
                                  (ixsnd z)))` THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL; TR_TENSOR_TPOW_APPLY; RING_PRODUCT;
             TR_TENSOR_LAYOUT_COND_01];
    REWRITE_TAC[tr_tensor_layout_local] THEN
    MAP_EVERY X_GEN_TAC [`s:S`; `z:idx`; `z':idx`] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW;
                 RH_TENSOR_RATE_COPY_MASK_SHARED_REL; rh_tensor_rate_copy_mask_sites;
                 TR_BASIC_FINITE_IXPOW] THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN STRIP_TAC THEN
    REMOVE_THEN "word" (fun th ->
      MP_TAC(SPEC `ixfst (z:idx)` th) THEN MP_TAC(SPEC `ixfst (z':idx)` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; TR_BASIC_IXFUN_EQ] THEN
    ASM_SMT_TAC[tr_tensor_layout_at];
    X_GEN_TAC `w:idx` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW;
                 RH_TENSOR_RATE_COPY_MASK_SHARED_REL; TR_BASIC_FINITE_IXPOW] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND) THEN STRIP_TAC THEN
    REMOVE_THEN "word" (MP_TAC o SPEC `ixfst (w:idx)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPOW_APPLY] THEN
    SUBGOAL_THEN
     `ring_product k {i | i < n}
        (\i. (t:idx->A) (ixapp {i | i < n}
                (ixfun {d | d < n} (\d. ixfst (ixapp {d | d < n} (ixfst w) d))) i)) =
      ring_product k {i | (i:num) < n} (\d. t (ixfst (ixapp {d | d < n} (ixfst w) d)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Ia:idx->bool`; `Ib:idx->bool`; `J:idx->bool`; `L:(S)layout`;
                   `t:idx->A`; `j:idx->idx`; `r:idx->idx->idx`; `P:idx->bool`; `n:num`;
                   `\d. ixfst (ixapp {i | (i:num) < n} (ixfst (w:idx)) d)`;
                   `\d. ixsnd (ixapp {i | (i:num) < n} (ixfst (w:idx)) d)`; `ixsnd (w:idx)`]
      RH_TENSOR_RATE_COPY_COST_VALUES) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let RH_TENSOR_RATE_COPY_COST_PAY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) m c x y z n.
        rh_tensor_rate_copy_fits k p m c
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_pow k x n) m)
              (tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_pow k y n) z)
        ==> tr_schanuel_tensor_price_is_price k p /\
            x IN tr_schanuel_tensor_price_obj k /\ m IN tr_schanuel_tensor_price_obj k /\
            y IN tr_schanuel_tensor_price_obj k /\ z IN tr_schanuel_tensor_price_obj k /\
            ~(y = tr_schanuel_tensor_price_obj_zero k) /\
            ~(z = tr_schanuel_tensor_price_obj_zero k)
        ==> &n * p y <= &n * p x + c - p z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_tensor_rate_copy_fits k (p:(S)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_obj_pow k y n) ((&n * p x + c) - p z)`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_COPY_FITS_CANCEL; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      RH_TENSOR_RATE_COPY_FITS_RES; RH_TENSOR_RATE_COPY_FITS_MUL; RH_TENSOR_RATE_COPY_FITS_POW;
      RH_TENSOR_RATE_COPY_FITS_SELF; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ASM_SIMP_TAC[rh_tensor_rate_copy_fits; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_PRICE_POW] THEN
  REAL_ARITH_TAC);;

let RH_TENSOR_RATE_COPY_MASK_MANY = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Ia:idx->bool) (a:idx->S)
    (Ib:idx->bool) (b:idx->S) (L:(S)layout) t (J:idx->bool) j.
        INFINITE (ring_carrier k) /\ tr_schanuel_tensor_price_is_price k p /\
        FINITE Ia /\ ~(Ia = {}) /\ FINITE Ib /\ FINITE J /\ ~(J = {}) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> j x IN J) /\
        (!i x y. i IN Ia /\ ~(t x = ring_0 k) /\ ~(t y = ring_0 k) /\
                 tr_tensor_layout_rel L (a i) x y
                 ==> j x = j y)
        ==> p (rh_tensor_rate_copy_lot k
                 (tr_tensor_layout_prod L (tr_tensor_layout_shared Ib b J))
                 (\z. if !kk. kk IN Ib ==> ixapp Ib (ixsnd z) kk = j (ixfst z)
                      then t (ixfst z) else ring_0 k)) <=
            p (rh_tensor_rate_copy_lot k L t) +
            (tr_schanuel_tensor_price_price_width k p (ixsum Ia Ib) (ixcase a b) -
             tr_schanuel_tensor_price_price_width k p Ia a) * tr_tensor_bits J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  SUBGOAL_THEN
   `rh_tensor_rate_copy_lot k (L:(S)layout) (t:idx->A) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_tensor_rate_copy_lot; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
                 tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_width k (p:(S)layout#(idx->A)->real) Ia a <=
    tr_schanuel_tensor_price_price_width k p (ixsum Ia Ib) (ixcase a b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO; TR_BASIC_FINITE_IXSUM;
      RH_TENSOR_RATE_FLAT_LAW_IMAGE_IXCASE; SUBSET_UNION];
    ALL_TAC] THEN
  W(fun (_,w) -> ASM_CASES_TAC (mk_eq(rand(lhand w),
     `tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)`))) THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_ZERO; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
     REAL_LE_MUL; TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_tensor_rate_copy_lot k (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared Ib (b:idx->S) J))
      (\z. if !kk:idx. kk IN (Ib:idx->bool) ==> ixapp Ib (ixsnd z) kk = (j:idx->idx) (ixfst z)
           then (t:idx->A) (ixfst z) else ring_0 k) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_copy_lot; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
     tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_REL_PROD;
     RH_TENSOR_RATE_COPY_MASK_IXPROD_FST_SND; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN Ia
        ==> ?r. (!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> r x IN J) /\
                tr_tensor_layout_at L ((a:idx->S) i) r /\
                (!x kk. x IN tr_tensor_layout_fmt L /\ kk IN J /\
                        ~((t:idx->A) x = ring_0 k) /\ (j:idx->idx) x = kk ==> r x = kk)`
  MP_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(S)layout`; `(a:idx->S) i`; `J:idx->bool`;
                   `\x kk. ~((t:idx->A) x = ring_0 k) /\ (j:idx->idx) x = kk`]
      RH_TENSOR_RATE_COPY_MASK_EXTRACT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[]; REWRITE_TAC[]];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `r:idx->idx->idx`)] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_COPY_MASK_HOMOGENIZE THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_width k (p:(S)layout#(idx->A)->real)
                (ixsum Ia Ib) (ixcase a b) * tr_tensor_bits (J:idx->bool)` THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_COPY_MASK_MASKS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_width k (p:(S)layout#(idx->A)->real)
                (ixsum Ia Ib) (ixcase a b) * c` THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixpow (J:idx->bool) n`) THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_PROFILE_IXPOW_NE] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:idx->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:(S)layout#(idx->A)->real`))) THEN
  ASM_REWRITE_TAC[rh_tensor_rate_copy_mask_price_bound] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_COPY_COST_GET) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    DISCH_THEN(MP_TAC o MATCH_MP (MATCH_MP RH_TENSOR_RATE_COPY_COST_PAY th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; rh_tensor_rate_copy_lot;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_COND_01;
      TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE; TR_TENSOR_FLAT_PROFILE_IXPOW_NE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_LABEL;
               TR_TENSOR_FLAT_PROFILE_IXPOW_NE;
               TR_TENSOR_BITS_FUN] THEN
  REAL_ARITH_TAC);;

let RH_TENSOR_RATE_LABEL_COPY_BOUND = prove
 (`rh_tensor_rate_label_copy_bound (:A) (:S)`,
  REWRITE_TAC[rh_tensor_rate_label_copy_bound; rh_tensor_rate_label_copy_bound_copy] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?oa:idx. oa IN Ia` (X_CHOOSE_TAC `oa:idx`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `(a:idx->S) oa`; `J:idx->bool`;
                 `\x:idx kk:idx. ~((t:idx->idx->A) kk x = ring_0 (k:A ring))`]
    RH_TENSOR_RATE_COPY_MASK_EXTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_reads];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jj:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x kk. x IN tr_tensor_layout_fmt (L:(S)layout) /\ kk IN J /\ ~(kk = jj x)
                       ==> (t:idx->idx->A) kk x = ring_0 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(S)layout)
                    ==> ring_sum (k:A ring) J (\kk. (t:idx->idx->A) kk x) = t (jj x) x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(S)layout#(idx->A)->real`; `Ia:idx->bool`; `a:idx->S`;
                 `Ib:idx->bool`; `b:idx->S`; `L:(S)layout`;
                 `\x. ring_sum (k:A ring) J (\kk. (t:idx->idx->A) kk x)`;
                 `J:idx->bool`; `jj:idx->idx`] RH_TENSOR_RATE_COPY_MASK_MANY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_IN; rh_tensor_rate_reads];
    ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_copy_lot] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  AP_TERM_TAC THEN REWRITE_TAC[rh_tensor_rate_stamp] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; RH_TENSOR_RATE_COPY_MASK_SHARED_REL] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY] THEN
  MAP_EVERY X_GEN_TAC [`x:idx`; `w:idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_SINGLE THEN
  EXISTS_TAC `(jj:idx->idx) x` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; TR_TENSOR_LAYOUT_COND_01] THEN
  CONJ_TAC THENL [ALL_TAC; COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]] THEN
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPI_EXT;
    TR_BASIC_IXFUN_IN_IXPI]);;
