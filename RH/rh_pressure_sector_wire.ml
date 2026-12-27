(* ========================================================================= *)
(* The one-row one-tap array (coefficient 1 on the diagonal of the two       *)
(* degrees): its pressure, evaluated through the geometric partition sum     *)
(* (RH_GRADED_PRESSURE_WIRE); each contributing sector is a shared word      *)
(* label between the two sites (its cost: RH_GRADED_WIRE_COST).              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_rate.ml,                                  *)
(* RH/rh_pressure_sector_geometric.ml, RH/rh_price_view_sum.ml,              *)
(* Tensor/tr_tensor_flat_geometry.ml, RH/rh_pressure_sector_transform.ml).   *)
(*  - One row x and one tap i: rh_graded_x a = {x} and rh_graded_i a = {i};  *)
(*    the label set has at most one element and is nonempty.                 *)
(*  - RH_GRADED_PRESSURE_WIRE is the last conjunct of rh_graded_laws         *)
(*    (RH/rh_pressure_sector_law.ml) for a plane price; log is applied to    *)
(*    a positive argument (when the norm is 0 the product is 0).             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_rate.ml";;
needs "RH/rh_pressure_sector_geometric.ml";;
needs "RH/rh_price_view_sum.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_WIRE_ITERATE_COMPONENTS = prove
 (`!(s:K->bool) (w:K->(X->num)#(I->num)).
        FINITE s
        ==> iterate rh_graded_deg_add s w =
            ((\x. nsum s (\i. FST (w i) x)),(\j. nsum s (\i. SND (w i) j)))`,
  MATCH_ACCEPT_TAC RH_GRADED_TRANSFORM_ITERATE_COMPONENTS);;

let RH_GRADED_WIRE_DIAG_WORD = prove
 (`!(x:idx) (i:idx) n m u.
        u IN rh_graded_word (+) n m
        ==> (\j. ((\y:idx. if y = x then u j else 0),
                  (\l:idx. if l = i then u j else 0))) IN
            rh_graded_word rh_graded_deg_add n
              ((\y:idx. if y = x then m else 0),(\l:idx. if l = i then m else 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM] THEN STRIP_TAC THEN
  SIMP_TAC[rh_graded_word; IN_ELIM_THM; CONJUNCT2(CONJUNCT2 RH_GRADED_DEG_ADD_MONOIDAL);
    RH_GRADED_WIRE_ITERATE_COMPONENTS; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[PAIR_EQ; FUN_EQ_THM; COND_ID] THEN
  ASM_SMT_TAC[NSUM_0; ETA_AX]);;

let RH_GRADED_WIRE_DECODE_DIAG = prove
 (`!(x:idx) (i:idx) m.
        rh_graded_deg_decode {x} {i}
          (rh_graded_deg_code {x} {i}
             ((\y. if y = x then m else 0),(\l. if l = i then m else 0))) =
        ((\y. if y = x then m else 0),(\l. if l = i then m else 0))`,
  ASM_SIMP_TAC[RH_GRADED_DEG_CODE; FINITE_SING; rh_graded_degs; IN_ELIM_THM; IN_SING]);;

let RH_GRADED_WIRE_COST = prove
 (`!(k:A ring) v P a x i l0 n m.
        rh_plane_price k v P /\ rh_graded k a /\
        (!l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==> l = l') /\
        l0 IN rh_graded_l a /\
        rh_graded_x a = {x} /\ rh_graded_i a = {i} /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff a l d =
                   if FST d x = SND d i then ring_1 k else ring_0 k) /\
        0 < n
        ==> rh_graded_cost k a P n
              ((\y:idx. if y = x then m else 0),(\l:idx. if l = i then m else 0)) =
            SOME(norm (rh_graded_tap a i - rh_graded_row a x) *
                 log (&(CARD (rh_graded_word (+) n m))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_graded_l (a:(A)rh_graded))` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_price (k:A ring) tr_tensor_flat_width v (P:plane_price)`
  ASSUME_TAC THENL [ASM_MESON_TAC[rh_plane_price]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_price]; ALL_TAC] THEN
  ABBREV_TAC `dg = \m:num. ((\y:idx. if y = x then m else 0),(\l:idx. if l = i then m else 0))` THEN
  SUBGOAL_THEN `!m:num. dg m IN rh_graded_degrees (a:(A)rh_graded) /\
                        FST ((dg:num->(idx->num)#(idx->num)) m) x = m /\
                        SND (dg m) i = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "dg" THEN
    ASM_REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y:idx. if y = x then m else 0),(\l:idx. if l = i then m else 0)) =
    (dg:num->(idx->num)#(idx->num)) m`
  SUBST1_TAC THENL [EXPAND_TAC "dg" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `X = IMAGE (\u:num->num. ixfun {j:num | j < n} (\j. Ixn (u j)))
                        (rh_graded_word ((+):num->num->num) n (m:num))` THEN
  ABBREV_TAC
   `FF = \c. ixpair (ixfun {j:num | j < n} (\j. l0:idx))
                   (ixfun {j:num | j < n}
                     (\j. rh_graded_code (a:(A)rh_graded)
                            ((dg:num->(idx->num)#(idx->num))
                               (rh_graded_ixnum (ixapp {j:num | j < n} c j)))))` THEN
  SUBGOAL_THEN `FINITE (rh_graded_x (a:(A)rh_graded)) /\ FINITE (rh_graded_i a)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[FINITE_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN (X:idx->bool) <=> ?u. u IN rh_graded_word ((+):num->num->num) n (m:num) /\
                       c = ixfun {j:num | j < n} (\j. Ixn (u j))`
  (LABEL_TAC "X") THENL
   [EXPAND_TAC "X" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN rh_graded_word ((+):num->num->num) n (m:num)
        ==> (FF:idx->idx) (ixfun {j:num | j < n} (\j. Ixn (u j))) =
            ixpair (ixfun {j:num | j < n} (\j. l0:idx))
                   (rh_graded_word_code (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n
                      (\j. (dg:num->(idx->num)#(idx->num)) (u j))) /\
            (\j. dg (u j)) IN
            rh_graded_word rh_graded_deg_add n ((dg:num->(idx->num)#(idx->num)) m)`
  (LABEL_TAC "FF") THENL
   [X_GEN_TAC `u:num->num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "FF" THEN
      SIMP_TAC[TR_BASIC_IXPAIR; rh_graded_word_code; rh_graded_code; TR_BASIC_IXFUN_EQ;
        FINITE_NUMSEG_LT; TR_BASIC_IXAPP_IXFUN; RH_GRADED_IXNUM_IXN];
      EXPAND_TAC "dg" THEN ASM_SIMP_TAC[RH_GRADED_WIRE_DIAG_WORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n
      ((dg:num->(idx->num)#(idx->num)) m)) =
    rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n (dg m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_GRADED_SECTOR_VIEW_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN (X:idx->bool) ==> (FF:idx->idx) c IN rh_graded_indices (rh_graded_l (a:(A)rh_graded))
                             (rh_graded_x a) (rh_graded_i a) n
                             ((dg:num->(idx->num)#(idx->num)) m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[rh_graded_indices;
      TR_BASIC_IXPAIR_IN_IXPROD; ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
        rh_graded_word_codes; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c c'. c IN (X:idx->bool) /\ c' IN X /\ (FF:idx->idx) c = FF c' ==> c = c'`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(FF:idx->idx) c = FF c'` THEN ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(\j. (dg:num->(idx->num)#(idx->num)) ((u:num->num) j)) = (\j. dg ((u':num->num) j))`
    MP_TAC THENL
     [ASM_SMT_TAC[RH_GRADED_WORD_CODE; rh_graded_degrees];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun ffinj -> SUBGOAL_THEN
   `!d. d IN rh_graded_degrees (a:(A)rh_graded) /\ FST d x = SND d i
        ==> d = (dg:num->(idx->num)#(idx->num)) (FST d x)`
  (LABEL_TAC "diag") THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM;
                                 IN_SING] THEN
    STRIP_TAC THEN EXPAND_TAC "dg" THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                               (rh_graded_i a) n ((dg:num->(idx->num)#(idx->num)) m)
        ==> rh_graded_sector (k:A ring) a n (dg m) z =
            rh_view_push k (X:idx->bool) (FF:idx->idx) (\c. ring_1 k) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z IN IMAGE (FF:idx->idx) X` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c:idx` STRIP_ASSUME_TAC o REWRITE_RULE[IN_IMAGE]) THEN
      ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_PUSH_INJECTIVE o rand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[RING_1; ffinj]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `c IN (X:idx->bool)` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[rh_graded_sector; TR_BASIC_IXPAIR; rh_graded_word_code] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[rh_graded_decode; RH_GRADED_WIRE_DECODE_DIAG];
      ASM_SIMP_TAC[RH_VIEW_PUSH_OF_NOT_MEM] THEN
      ASM_CASES_TAC `rh_graded_sector (k:A ring) a n
                       ((dg:num->(idx->num)#(idx->num)) m) z = ring_0 k` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(z IN IMAGE (FF:idx->idx) X)` THEN REWRITE_TAC[IN_IMAGE] THEN
      MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `(dg:num->(idx->num)#(idx->num)) m`; `z:idx`]
        RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `z IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                     (rh_graded_i a) n ((dg:num->(idx->num)#(idx->num)) m)` THEN
      REWRITE_TAC[rh_graded_indices] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
      SUBGOAL_THEN `!j. j < n ==> FST ((w:num->(idx->num)#(idx->num)) j) x = SND (w j) i`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `~(rh_graded_sector (k:A ring) a n
                        ((dg:num->(idx->num)#(idx->num)) m) z = ring_0 k)` THEN
        REWRITE_TAC[rh_graded_sector] THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        ALL_TAC] THEN
      ABBREV_TAC `u = \j:num. if j < n then FST ((w:num->(idx->num)#(idx->num)) j) x else 0` THEN
      SUBGOAL_THEN `(u:num->num) IN rh_graded_word ((+):num->num->num) n (m:num)`
      ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN SIMP_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM; GSYM NOT_LT] THEN
        TRANS_TAC EQ_TRANS
         `nsum {j:num | j < n} (\j. FST ((w:num->(idx->num)#(idx->num)) j) x)` THEN
        CONJ_TAC THENL [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC
         `w IN rh_graded_word rh_graded_deg_add n ((dg:num->(idx->num)#(idx->num)) m)` THEN
        REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o AP_TERM `\p:(idx->num)#(idx->num). FST p x` o CONJUNCT2) THEN
        ASM_SIMP_TAC[RH_GRADED_WIRE_ITERATE_COMPONENTS; FINITE_NUMSEG_LT];
        ALL_TAC] THEN
      EXISTS_TAC `ixfun {j:num | j < n} (\j. Ixn ((u:num->num) j))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        ASM_SMT_TAC[]] THEN
      USE_THEN "FF" (MP_TAC o SPEC `u:num->num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      UNDISCH_THEN `ixpair (ixfst z) (ixsnd z) = z`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN
      CONJ_TAC THENL
      [(MATCH_MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. rh_graded_l (a:(A)rh_graded)`;
                             `\j:num. rh_graded_l (a:(A)rh_graded)`] TR_BASIC_IXPI_EXT) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow] THEN
        SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
                 TR_BASIC_IXAPP_IXFUN] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT];
        ASM_SMT_TAC[]]);
       (ASM_REWRITE_TAC[rh_graded_word_code] THEN
        SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        EXPAND_TAC "u" THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "diag" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[])]];
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `rh_view_comap (X:idx->bool)
      (rh_graded_sector_view (a:(A)rh_graded) n ((dg:num->(idx->num)#(idx->num)) m))
      (FF:idx->idx) =
    rh_view_copies X {rh_graded_tap a i, rh_graded_row a x} (\c:idx. c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_EXT] THEN
    MAP_EVERY X_GEN_TAC [`t:real^2`; `c:idx`; `c':idx`] THEN
    SIMP_TAC[RH_VIEW_REL_COPIES; FINITE_INSERT; FINITE_SING; RH_VIEW_REL_COMAP] THEN
    ASM_CASES_TAC `c IN (X:idx->bool) /\ c' IN X` THENL
     [ALL_TAC; ASM_REWRITE_TAC[CONJ_ASSOC]] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN MP_TAC) THEN
    USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `u':num->num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun u -> USE_THEN "FF" (MP_TAC o SPEC u) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)])
     [`u:num->num`; `u':num->num`] THEN
    MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `(dg:num->(idx->num)#(idx->num)) m`]
         RH_GRADED_WORD_CODES_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "sub")] THEN
  SUBGOAL_THEN
   `!v. v IN rh_graded_word ((+):num->num->num) n (m:num)
        ==> rh_graded_word_code (rh_graded_x (a:(A)rh_graded)) (rh_graded_i a) n
              (\j. (dg:num->(idx->num)#(idx->num)) (v j)) IN
            rh_graded_word_codes (rh_graded_x a) (rh_graded_i a) n (dg m)`
  (LABEL_TAC "cd") THENL
   [ASM_SMT_TAC[rh_graded_word_codes; FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_sector_view; RH_VIEW_REL_PROD_PAIR; RH_VIEW_REL_POW; RH_VIEW_REL_COMAP;
    CONJUNCT1(SPEC_ALL RH_VIEW_REL_CENTER); GSYM rh_graded_l] THEN
  SUBGOAL_THEN `ixfun {j:num | j < n} (\j. l0:idx) IN ixpow (rh_graded_l (a:(A)rh_graded)) n`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> USE_THEN "cd" (fun cd -> let th' = MATCH_MP cd th in
     ASSUME_TAC th' THEN USE_THEN "sub" (fun sub -> ASSUME_TAC(MATCH_MP sub th'))))
   [ASSUME `(u:num->num) IN rh_graded_word (+) n m`;
    ASSUME `(u':num->num) IN rh_graded_word (+) n m`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p q. rh_view_rel (rh_graded_degree_view (a:(A)rh_graded)) t
            (rh_graded_deg_code {x} {i} ((dg:num->(idx->num)#(idx->num)) p))
            (rh_graded_deg_code {x} {i} (dg q)) <=>
          (t = rh_graded_row a x ==> p = q) /\ (t = rh_graded_tap a i ==> p = q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_REL; rh_graded_code; rh_graded_deg_rel];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i'. i' < n
         ==> rh_view_rel (rh_view_center (rh_graded_label (a:(A)rh_graded))) t
               (ixapp {i | i < n} (ixfun {j:num | j < n} (\j. l0:idx)) i')
               (ixapp {i | i < n} (ixfun {j:num | j < n} (\j. l0)) i')`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    MATCH_MP_TAC RH_VIEW_REFL THEN
    ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL RH_VIEW_REL_CENTER); GSYM rh_graded_l];
    ALL_TAC] THEN
  SIMP_TAC[rh_graded_word_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IDX_INJ] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (X:idx->bool) /\ ~(X = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; RH_GRADED_WORD_FINITE_NUM; IMAGE_EQ_EMPTY; RH_GRADED_WORD_CARD_POS;
     CARD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_cost] THEN
  TRANS_TAC EQ_TRANS
   `rh_price_cost (k:A ring) (P:plane_price)
      (rh_graded_sector_view (a:(A)rh_graded) n ((dg:num->(idx->num)#(idx->num)) m))
      (rh_view_push k (X:idx->bool) (FF:idx->idx) (\c. ring_1 k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_graded_sector_view (a:(A)rh_graded) n
                    ((dg:num->(idx->num)#(idx->num)) m)`;
                 `X:idx->bool`; `FF:idx->idx`; `\c:idx. ring_1 (k:A ring)`]
         RH_PRICE_COST_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_1; RH_GRADED_SECTOR_VIEW_FINITE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RH_PRICE_COST_COPIES; FINITE_INSERT; FINITE_SING; NOT_INSERT_EMPTY;
    TR_TENSOR_FLAT_CAP_WIDTH_PAIR; dist; injectivity "option"] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "X" THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  REWRITE_TAC[RH_GRADED_WORD_FINITE_NUM] THEN
  MAP_EVERY X_GEN_TAC [`u1:num->num`; `u2:num->num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_GRADED_WORD_EXT THEN
  MAP_EVERY EXISTS_TAC [`((+):num->num->num)`; `n:num`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ixfun {j:num | j < n} (\j. Ixn ((u1:num->num) j)) =
               ixfun {j:num | j < n} (\j. Ixn ((u2:num->num) j))` THEN
  SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IDX_INJ]);;

let RH_GRADED_PRESSURE_WIRE = prove
 (`!(k:A ring) v P a x i b.
        rh_plane_price k v P /\ rh_graded k a /\
        (!l l'. l IN rh_graded_l a /\ l' IN rh_graded_l a ==> l = l') /\
        ~(rh_graded_l a = {}) /\
        rh_graded_x a = {x} /\ rh_graded_i a = {i} /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff a l d =
                   if FST d x = SND d i then ring_1 k else ring_0 k) /\
        b < &0 /\
        (!d. d IN rh_graded_degrees a /\ FST d x = SND d i
             ==> rh_graded_score a d = b * &(FST d x))
        ==> rh_graded_pressure k a P =
            lib_ereal (norm (rh_graded_tap a i - rh_graded_row a x) *
                       log (&1 / (&1 - exp (b / norm (rh_graded_tap a i -
                                                     rh_graded_row a x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~(rh_graded_l (a:(A)rh_graded) = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN DISCH_THEN(X_CHOOSE_TAC `l0:idx`) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                `a:(A)rh_graded`; `x:idx`; `i:idx`; `l0:idx`] RH_GRADED_WIRE_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `r = norm (rh_graded_tap (a:(A)rh_graded) i - rh_graded_row a x)` THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ABBREV_TAC `dg = \m:num. ((\y:idx. if y = x then m else 0),(\l:idx. if l = i then m else 0))` THEN
  SUBGOAL_THEN `!m:num. dg m IN rh_graded_degrees (a:(A)rh_graded) /\
                        FST ((dg:num->(idx->num)#(idx->num)) m) x = m /\
                        SND (dg m) i = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "dg" THEN
    ASM_REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. 0 < n
          ==> rh_graded_sector_nonzero (k:A ring) a n ((dg:num->(idx->num)#(idx->num)) m) /\
              rh_graded_rate k a P n (dg m) =
              (r * log (&(CARD (rh_graded_word ((+):num->num->num) n m))) + b * &m) / &n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_COST_EQ_BOT; rh_graded_rate; rh_bot_unbot];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d. 0 < n /\ d IN rh_graded_degrees (a:(A)rh_graded) /\
          rh_graded_sector_nonzero (k:A ring) a n d
          ==> d = (dg:num->(idx->num)#(idx->num)) (FST d x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FST d x = SND (d:(idx->num)#(idx->num)) i` ASSUME_TAC THENL
     [UNDISCH_TAC `rh_graded_sector_nonzero (k:A ring) a n d` THEN
      ASM_SIMP_TAC[rh_graded_sector_nonzero; RH_GRADED_SECTOR_VIEW_CARRIER; FINITE_SING] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`a:(A)rh_graded`; `n:num`; `d:(idx->num)#(idx->num)`; `z:idx`]
        RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
      ASM_REWRITE_TAC[FINITE_SING] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `!j. j < n ==> FST ((w:num->(idx->num)#(idx->num)) j) x = SND (w j) i`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `~(rh_graded_sector (k:A ring) a n d z = ring_0 k)` THEN
        REWRITE_TAC[rh_graded_sector] THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        ALL_TAC] THEN
      UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n (d:(idx->num)#(idx->num))` THEN
      REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SIMP_TAC[RH_GRADED_WIRE_ITERATE_COMPONENTS; FINITE_NUMSEG_LT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `d IN rh_graded_degrees (a:(A)rh_graded)` THEN
    ASM_REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; IN_SING] THEN
    STRIP_TAC THEN EXPAND_TAC "dg" THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:real`; `b:real`] RH_GRADED_WORD_WIRE_LE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rh_graded_pressure; GSYM LIB_EREAL_LE_ANTISYM] THEN
  MP_TAC(ISPEC
   `{lib_ereal (rh_graded_rate (k:A ring) a P n d) | n,d |
     0 < n /\ d IN rh_graded_degrees (a:(A)rh_graded) /\
     rh_graded_sector_nonzero k a n d}` LIB_EREAL_SUP) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "lub")) THEN CONJ_TAC THENL
   [REMOVE_THEN "lub" MATCH_MP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = (dg:num->(idx->num)#(idx->num)) (FST d x)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LIB_EREAL_LE] THEN
    ASM_SMT_TAC[];
    MP_TAC(ISPEC
     `lib_ereal_sup {lib_ereal (rh_graded_rate (k:A ring) a P n d) | n,d |
        0 < n /\ d IN rh_graded_degrees (a:(A)rh_graded) /\
        rh_graded_sector_nonzero k a n d}` LIB_EREAL_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LIB_EREAL_LE] THENL
     [REMOVE_THEN "ub" (MP_TAC o SPECL [`1`; `(dg:num->(idx->num)#(idx->num)) 0`]) THEN
      ASM_SIMP_TAC[ARITH; LIB_EREAL_LE];
      ASM_SMT_TAC[LIB_EREAL_LE]]]);;
