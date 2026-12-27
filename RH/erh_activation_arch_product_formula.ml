(* ========================================================================= *)
(* Product formula comparison of pressures (general number field K).         *)
(*                                                                           *)
(* General version of RH/rh_activation_arch_product_formula.ml, whose        *)
(* RH_ACTIVATION_ARCH_PF_PRESSURE had integer coefficient arrays (O_K = Z).  *)
(*                                                                           *)
(*   RH_ACTIVATION_ARCH_PF_VIEW       the product formula on separating      *)
(*                                    views (the theorem of that file, which *)
(*                                    is already general)                    *)
(*   ERH_ACTIVATION_ARCH_PF_PRESSURE  the product formula estimate on a      *)
(*                                    graded array with coefficients in O_K  *)
(*                                                                           *)
(* Encoding (as in RH/rh_activation_arch_product_formula.ml).                *)
(*  - The field of the cold price is a:A ring with rh_cold_price a H; the    *)
(*    number field K is k:B ring with number_field k, the map from K to the  *)
(*    field of the cold price is i:B->A with ring_homomorphism (k,a) i, and  *)
(*    the product formula of H at i is                                       *)
(*    rh_cold_price_product_formula_at a H k i. A finite set of finite       *)
(*    places is a FINITE subset s of tr_arith_fin_place k; the weight of     *)
(*    the place v is tr_arith_place_weight k (INR v). Families of samples    *)
(*    are pairs of families av, price indexed by the places of s, and a      *)
(*    function q on samples is q applied to the place and the data of the    *)
(*    sample.                                                                *)
(*  - The coefficient array is cf:idx->(idx->num)#(idx->num)->B with values  *)
(*    in ring_carrier (ring_of_integers k) on the labels and degrees; the    *)
(*    map from O_K to K is the identity (O_K is a subring of k on the type   *)
(*    B), so the coefficients of the graded arrays are i (cf l d) and the    *)
(*    summand at an infinite place is w (cf (FST p) (SND p)) for             *)
(*    w IN infinite_places k. The label, row and tap sets are finite sets    *)
(*    Ls, Xs, Is of idx, the degrees are rh_graded_degs Xs Is, and the sum   *)
(*    runs over Ls CROSS rh_graded_degs Xs Is (family_summable, through      *)
(*    lift); the budget is a function on degrees, additive for               *)
(*    rh_graded_deg_add; neg, pos are (A)rh_graded with rh_graded a and the  *)
(*    sets Ls, Xs, Is; a pressure equal to the real r is                     *)
(*    rh_graded_pressure a neg H = lib_ereal r.                              *)
(* The proof uses RH_ACTIVATION_ARCH_PF_ARITHMETIC of                        *)
(* RH/rh_activation_arch_product_formula.ml (it does not depend on K).       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
needs "RH/rh_pressure_sector_defs.ml";;
needs "Tensor/rh_price_view_push.ml";;
needs "RH/rh_activation_arch_word.ml";;
needs "RH/rh_pressure_sector_basic.ml";;
needs "RH/rh_activation_arch_product_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Product formula estimate on a graded array with coefficients in O_K.      *)
(* ------------------------------------------------------------------------- *)

let ERH_ACTIVATION_ARCH_PF_PRESSURE = prove
 (`!(a:A ring) (H:plane_price) (k:B ring) (i:B->A)
    (Ls:idx->bool) (Xs:idx->bool) (Is:idx->bool)
    (cf:idx->(idx->num)#(idx->num)->B)
    (budget:(idx->num)#(idx->num)->real).
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        FINITE Ls /\ FINITE Xs /\ FINITE Is /\
        (!l d. l IN Ls /\ d IN rh_graded_degs Xs Is
               ==> cf l d IN ring_carrier (ring_of_integers k)) /\
        (!d e. d IN rh_graded_degs Xs Is /\ e IN rh_graded_degs Xs Is
               ==> budget (rh_graded_deg_add d e) = budget d + budget e) /\
        (!w. w IN infinite_places k
             ==> family_summable (Ls CROSS rh_graded_degs Xs Is)
                   (\p. lift(w (cf (FST p) (SND p)) *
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
                         ==> rh_graded_coeff neg l d = i (cf l d)) /\
                  (!l d. l IN Ls /\ d IN rh_graded_degs Xs Is
                         ==> rh_graded_coeff pos l d = i (cf l d)) /\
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
     `\p:idx#((idx->num)#(idx->num)).
        (cf:idx->(idx->num)#(idx->num)->B) (FST p) (SND p)`;
     `\p:idx#((idx->num)#(idx->num)). (budget:(idx->num)#(idx->num)->real) (SND p)`]
    (INST_TYPE [`:idx`,`:A`] RH_ACTIVATION_ARCH_ARCH_WORDS)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_CROSS; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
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
   [ASM_SMT_TAC[RH_ACTIVATION_ARCH_PF_SECTOR_FINITE; RH_GRADED_SECTOR_VIEW_SEPARATES];
    ALL_TAC] THEN
  ABBREV_TAC `lab = \z j. ixapp {j:num | j < n} (ixfst z) j` THEN
  ABBREV_TAC `deg = \z j. rh_graded_decode (neg:(A)rh_graded)
                            (ixapp {j:num | j < n} (ixsnd z) j)` THEN
  ABBREV_TAC `TT = \z. ring_product (k:B ring) {j:num | j < n}
                      (\j. (cf:idx->(idx->num)#(idx->num)->B)
                              ((lab:idx->num->idx) z j)
                              ((deg:idx->num->(idx->num)#(idx->num)) z j))` THEN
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
        (\j. i ((cf:idx->(idx->num)#(idx->num)->B) ((lab:idx->num->idx) z j)
                     ((deg:idx->num->(idx->num)#(idx->num)) z j)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "TT" THEN
      MP_TAC(ISPECL
       [`\j:num. (cf:idx->(idx->num)#(idx->num)->B) ((lab:idx->num->idx) z j)
                       ((deg:idx->num->(idx->num)#(idx->num)) z j)`;
        `{j:num | j < n}`]
       (MATCH_MP RING_HOMOMORPHISM_PRODUCT
         (ASSUME `ring_homomorphism (k:B ring,a:A ring) i`))) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; o_DEF; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_GRADED_SECTOR_APPLY; RING_PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z0. z0 IN rh_view_carrier (VV:(real^2)view) /\
                     ~((TT:idx->B) z0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_sector_nonzero; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN rh_view_carrier (VV:(real^2)view)
                    ==> (TT:idx->B) z IN ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN EXPAND_TAC "TT" THEN
    MATCH_MP_TAC RH_ACTIVATION_ARCH_PF_PRODUCT_INTEGRAL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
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
    ASM_SMT_TAC[REAL_LE_INV_EQ; TR_ARITH_PLACE_INV_FINRANK_LE_WEIGHT;
      tr_arith_place; FUN_IN_IMAGE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REMOVE_THEN "M" (K ALL_TAC) THEN
  UNDISCH_TAC `r - tau' / M < rh_graded_rate (a:A ring) neg H n d` THEN
  ASM_SIMP_TAC[rh_graded_rate; REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; REAL_LT_LDIV_EQ;
    REAL_FIELD `&0 < M ==> (r - t / M) * n = (M * n * r - t * n) / M`] THEN
  REAL_ARITH_TAC;
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RH_GRADED_RATE_LE_PRESSURE; rh_graded_rate; LIB_EREAL_LE]]);;
