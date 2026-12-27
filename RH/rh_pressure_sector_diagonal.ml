(* ========================================================================= *)
(* Diagonal transformations. To pay for a diagonal transformation of the     *)
(* degree legs that need not be integral, take a tensor product with a pure  *)
(* factor on a second set of degree legs and select the diagonal; on those   *)
(* legs there is a layout at each fixed total, so the pure factor is priced  *)
(* by its most expensive entry.                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml, Tensor/rh_price_view_api.ml,     *)
(* RH/rh_pressure_sector_transform.ml).                                      *)
(*  - A plane price is the predicate rh_plane_price k v P on the value       *)
(*    function P (the field k:A ring, the absolute value v); the cost of TT  *)
(*    on the view V is rh_price_cost k P V TT, a real option, with the order *)
(*    rh_bot_le and the sum rh_bot_add.                                      *)
(*  - RH_GRADED_COST_DIAG (the cost on V of the product of TT and U o f is   *)
(*    at most the sum of the costs of TT on V and of U on W): f maps the     *)
(*    carrier of V into that of W with rh_view_le (rh_view_comap             *)
(*    (rh_view_carrier V) W f) V and rh_view_separates W; the tensors take   *)
(*    values in the carrier of k.                                            *)
(*  - RH_GRADED_PRESSURE_DIAGONAL is the diagonal law of rh_graded_laws      *)
(*    (RH/rh_pressure_sector_law.ml) with the hypothesis rh_plane_price k v  *)
(*    P: r is an additive bijection from the degree set of b to that of a,   *)
(*    the function u o rh_graded_decode a is pure on the degree view of a,   *)
(*    the degree relations of b and a correspond under r                     *)
(*    (rh_graded_deg_rel), and log (v (u (r e))) is taken where u (r e) is   *)
(*    not ring_0 k.                                                          *)
(*  - Internal: RH_GRADED_DIAGONAL_COST_PURE (a pure tensor on the view of a *)
(*    layout costs at most r0 when log (v (TT x)) <= r0 at its nonzero       *)
(*    entries), _REINDEX_MAP (the reindexing of sector indices along r),     *)
(*    _U_PURE and _U_COST (the pure factor on words and its cost bound).     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_defs.ml";;
needs "RH/rh_pressure_sector_presentation.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "RH/rh_pressure_sector_axes.ml";;
needs "Tensor/rh_price_view_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_COST_DIAG = prove
 (`!(k:A ring) v P (V:(real^2)view) (W:(real^2)view) f TT U.
        rh_plane_price k v P /\
        FINITE (rh_view_carrier V) /\ FINITE (rh_view_carrier W) /\
        (!x. x IN rh_view_carrier V ==> f x IN rh_view_carrier W) /\
        rh_view_le (rh_view_comap (rh_view_carrier V) W f) V /\
        rh_view_separates W /\
        (!x. x IN rh_view_carrier V ==> TT x IN ring_carrier k) /\
        (!y. y IN rh_view_carrier W ==> U y IN ring_carrier k)
        ==> rh_bot_le
              (rh_price_cost k P V (\x. ring_mul k (TT x) (U (f x))))
              (rh_bot_add (rh_price_cost k P V TT) (rh_price_cost k P W U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (rh_view_prod (V:(real^2)view) (W:(real^2)view))
        ==> ixfst z IN rh_view_carrier V /\ ixsnd z IN rh_view_carrier W /\
            ixpair (ixfst z) (ixsnd z) = z`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_PROD] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN rh_view_carrier (rh_view_prod (V:(real^2)view) (W:(real^2)view))
        ==> tr_tensor_tmul (k:A ring) TT U z IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tmul; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_PRICE_COST_TMUL] THEN
  SUBGOAL_THEN
   `rh_price_cost (k:A ring) P (V:(real^2)view) (\x. ring_mul k (TT x) (U (f x))) =
    rh_price_cost k P V
      (rh_view_push k (rh_view_carrier (rh_view_prod V (W:(real^2)view))) ixfst
         (\z. ring_mul k (tr_tensor_tmul k TT U z)
                (if f (ixfst z) = ixsnd z then ring_1 k else ring_0 k)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[rh_view_push] THEN
    TRANS_TAC EQ_TRANS `ring_sum (k:A ring) {z | z IN rh_view_carrier (rh_view_prod (V:(real^2)view)
      (W:(real^2)view)) /\ ixfst z = x} (\z. if z = ixpair x ((f:idx->idx) x) then ring_mul k
      ((TT:idx->A) x) ((U:idx->A) (f x)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; TR_BASIC_IXPAIR; RH_VIEW_REL_PROD;
        TR_BASIC_IXPAIR_IN_IXPROD; RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:idx` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      FIRST_ASSUM(MP_TAC o SPEC `z:idx` o check (let tm = `ixpair` in fun th ->
        can (find_term ((=) tm)) (concl th) && is_forall (concl th))) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[tr_tensor_tmul] THEN
      ASM_SMT_TAC[RING_MUL_RID; RING_MUL; TR_BASIC_IXPAIR; RING_MUL_RZERO]];
    ALL_TAC] THEN
  TRANS_TAC RH_BOT_LE_TRANS `rh_price_cost (k:A ring) P (rh_view_prod (V:(real^2)view)
    (W:(real^2)view)) (\z. ring_mul k (tr_tensor_tmul k TT U z) (if (f:idx->idx) (ixfst z) = ixsnd z
    then ring_1 k else ring_0 k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_COST_PUSH; RING_MUL; RING_0; RING_1; rh_view_le; RH_VIEW_REL_COMAP;
      RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `{}:A->bool`; `rh_view_prod (V:(real^2)view) (W:(real^2)view)`;
                 `tr_tensor_tmul (k:A ring) TT U`;
                 `\z. if (f:idx->idx) (ixfst z) = ixsnd z then ring_1 (k:A ring)
                      else ring_0 k`] RH_PRICE_COST_MUL) THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) {}`;
                 `rh_view_prod (V:(real^2)view) (W:(real^2)view)`; `W:(real^2)view`;
                 `\z. (f:idx->idx) (ixfst z)`; `\z:idx. ixsnd z`] RH_VIEW_PURE_EQ) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_PROD]);;

let RH_GRADED_DIAGONAL_COST_PURE = prove
 (`!(k:A ring) v (P:plane_price) L TT r0.
        rh_flex_price k v P /\ FINITE (tr_tensor_layout_fmt L) /\
        rh_view_pure k (tr_tensor_layout_view L) TT /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)
             ==> log (v (TT x)) <= r0)
        ==> rh_bot_le (rh_price_cost k P (tr_tensor_layout_view L) TT) (SOME r0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_COST_VIEW] THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(real^2)layout) = {}` THENL
   [ASM_SMT_TAC[rh_flex_price; RH_BOT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\x. (v:A->real) ((TT:idx->A) x)) (tr_tensor_layout_fmt (L:(real^2)layout))`
               SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_PURE; TR_TENSOR_LAYOUT_PURE_VIEW_IFF; rh_flex_price;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; rh_log_bot; RH_BOT_LE; ABSOLUTE_VALUE_POS;
      ABSOLUTE_VALUE_0]);;

let RH_GRADED_DIAGONAL_SCORE_ITERATE = prove
 (`!(k:A ring) (a:(A)rh_graded).
        rh_graded k a
        ==> !s:K->bool. FINITE s
            ==> !f. (!i. i IN s ==> f i IN rh_graded_degrees a)
                    ==> iterate rh_graded_deg_add s f IN rh_graded_degrees a /\
                        rh_graded_score a (iterate rh_graded_deg_add s f) =
                        sum s (\i. rh_graded_score a (f i))`,
  MATCH_ACCEPT_TAC RH_GRADED_TRANSFORM_SCORE_ITERATE);;

let RH_GRADED_DIAGONAL_REINDEX_MAP = prove
 (`!(k:A ring) a b r n e.
     rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
     BIJ r (rh_graded_degrees b) (rh_graded_degrees a) /\
     (!d d'. d IN rh_graded_degrees b /\ d' IN rh_graded_degrees b
             ==> r (rh_graded_deg_add d d') = rh_graded_deg_add (r d) (r d')) /\
     e IN rh_graded_degrees b
     ==> ?E. BIJ E (rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n e)
                   (rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a) n
                                      (r e)) /\
             !z. z IN rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n e
                 ==> ixfst (E z) = ixfst z /\
                     !i. i < n
                         ==> rh_graded_decode a (ixapp {j | j < n} (ixsnd (E z)) i) =
                             r (rh_graded_decode b (ixapp {j | j < n} (ixsnd z) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `b:(A)rh_graded`; `a:(A)rh_graded`; `\l:idx. l`;
                `r:(idx->num)#(idx->num)->(idx->num)#(idx->num)`; `n:num`;
                `e:(idx->num)#(idx->num)`] RH_GRADED_PRES_REINDEX_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `E:idx->idx` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E")) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  REMOVE_THEN "E" (MP_TAC o SPEC `z:idx`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`{j:num | j < n}`; `\j:num. rh_graded_l (a:(A)rh_graded)`;
                       `\j:num. rh_graded_l (a:(A)rh_graded)`] TR_BASIC_IXPI_EXT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow] THEN
  ASM_MESON_TAC[rh_graded_indices; TR_BASIC_IXPROD_FST_SND]);;

let RH_GRADED_DIAGONAL_WORD_CODES_FINITE = prove
 (`!(b:(A)rh_graded) n e.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        e IN rh_graded_degrees b
        ==> FINITE (rh_graded_word_codes (rh_graded_x b) (rh_graded_i b) n e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_graded_word_codes] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC RH_GRADED_WORD_FINITE_DEG THEN
  UNDISCH_TAC `e IN rh_graded_degrees (b:(A)rh_graded)` THEN
  REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_SUBSET]);;

let RH_GRADED_DIAGONAL_CODE_LETTER = prove
 (`!(b:(A)rh_graded) n e c.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        e IN rh_graded_degrees b /\
        c IN rh_graded_word_codes (rh_graded_x b) (rh_graded_i b) n e
        ==> ?w. w IN rh_graded_word rh_graded_deg_add n e /\
                (!i. i < n
                     ==> ixapp {j | j < n} c i = rh_graded_code b (w i) /\
                         rh_graded_decode b (ixapp {j | j < n} c i) = w i /\
                         w i IN rh_graded_degrees b)`,
  ASM_SMT_TAC[rh_graded_word_codes; IN_IMAGE; rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA;
    rh_graded_word_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; rh_graded_code;
    RH_GRADED_PRES_DECODE_CODE]);;

let RH_GRADED_DIAGONAL_U_PURE = prove
 (`!(k:A ring) a b r u n e.
     rh_graded k a /\ rh_graded k b /\
     (!d. d IN rh_graded_degrees b ==> r d IN rh_graded_degrees a) /\
     rh_view_pure k (rh_graded_degree_view a) (\c. u (rh_graded_decode a c)) /\
     (!s d d'. d IN rh_graded_degrees b /\ d' IN rh_graded_degrees b
               ==> (rh_graded_deg_rel b s d d' <=>
                    rh_graded_deg_rel a s (r d) (r d'))) /\
     e IN rh_graded_degrees b
     ==> rh_view_pure k (tr_tensor_layout_view (rh_graded_word_layout b n e))
           (\c. ring_product k {i | i < n}
                  (\i. u (r (rh_graded_decode b (ixapp {j | j < n} c i)))))`,
  REPEAT STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  ASM_SIMP_TAC[RH_GRADED_VIEW_WORD_LAYOUT] THEN
  MATCH_MP_TAC RH_VIEW_PURE_PROD THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
  EXISTS_TAC
   `\c. (u:(idx->num)#(idx->num)->A)
          (rh_graded_decode (a:(A)rh_graded)
            (rh_graded_code a
              ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                 (rh_graded_decode (b:(A)rh_graded) (ixapp {j:num | j < n} c i)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `rh_graded_degree_view (a:(A)rh_graded)`;
      `rh_view_comap (rh_graded_word_codes (rh_graded_x (b:(A)rh_graded))
                                           (rh_graded_i b) n e)
                     (rh_view_pow (rh_graded_degree_view b) n) (\c. c)`;
      `\c. (u:(idx->num)#(idx->num)->A) (rh_graded_decode (a:(A)rh_graded) c)`;
      `\c. rh_graded_code (a:(A)rh_graded)
             ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                (rh_graded_decode (b:(A)rh_graded) (ixapp {j:num | j < n} c i)))`]
     RH_VIEW_PURE_PULL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP;
      RH_VIEW_REL_POW; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_GRADED_DIAGONAL_CODE_LETTER; RH_GRADED_DEGREE_VIEW_REL];
    REWRITE_TAC[RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_GRADED_DIAGONAL_CODE_LETTER; RH_GRADED_PRES_DECODE_CODE]]);;

let RH_GRADED_DIAGONAL_U_COST = prove
 (`!(k:A ring) v P a b r u eta_r n e.
     rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
     (!d. d IN rh_graded_degrees b ==> r d IN rh_graded_degrees a) /\
     (!d d'. d IN rh_graded_degrees b /\ d' IN rh_graded_degrees b
             ==> r (rh_graded_deg_add d d') = rh_graded_deg_add (r d) (r d')) /\
     rh_view_pure k (rh_graded_degree_view a) (\c. u (rh_graded_decode a c)) /\
     (!s d d'. d IN rh_graded_degrees b /\ d' IN rh_graded_degrees b
               ==> (rh_graded_deg_rel b s d d' <=>
                    rh_graded_deg_rel a s (r d) (r d'))) /\
     (!e. e IN rh_graded_degrees b /\ ~(u (r e) = ring_0 k)
          ==> rh_graded_score b e + log (v (u (r e))) <=
              rh_graded_score a (r e) + eta_r) /\
     e IN rh_graded_degrees b
     ==> rh_bot_le
           (rh_price_cost k P (tr_tensor_layout_view (rh_graded_word_layout b n e))
              (\c. ring_product k {i | i < n}
                     (\i. u (r (rh_graded_decode b (ixapp {j | j < n} c i))))))
           (SOME (rh_graded_score a (r e) + &n * eta_r - rh_graded_score b e))`,
  REPEAT STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  SUBGOAL_THEN `field (k:A ring) /\ absolute_value k v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN rh_graded_degrees (a:(A)rh_graded)
        ==> (u:(idx->num)#(idx->num)->A) d IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rh_graded_degree_view (a:(A)rh_graded)`;
                   `\c. (u:(idx->num)#(idx->num)->A) (rh_graded_decode (a:(A)rh_graded) c)`;
                   `rh_graded_code (a:(A)rh_graded) d`]
           RH_VIEW_PURE_IN_CARRIER_LEMMA) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; FUN_IN_IMAGE; RH_GRADED_PRES_DECODE_CODE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_DIAGONAL_COST_PURE THEN EXISTS_TAC `v:A->real` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RH_GRADED_WORD_LAYOUT_FMT; RH_GRADED_DIAGONAL_WORD_CODES_FINITE];
    ASM_SMT_TAC[RH_GRADED_DIAGONAL_U_PURE];
    REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  X_GEN_TAC `c:idx` THEN ASM_SIMP_TAC[RH_GRADED_WORD_LAYOUT_FMT] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_DIAGONAL_CODE_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_product (k:A ring) {i | i < n}
      (\i. (u:(idx->num)#(idx->num)->A)
             ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                (rh_graded_decode (b:(A)rh_graded) (ixapp {j | j < n} c i)))) =
    ring_product k {i | i < n} (\i. u (r ((w:num->(idx->num)#(idx->num)) i)))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (u:(idx->num)#(idx->num)->A)
              ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                 ((w:num->(idx->num)#(idx->num)) i)) IN ring_carrier (k:A ring) /\
            ~(u (r (w i)) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_ZERO; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `\i. (u:(idx->num)#(idx->num)->A)
                        ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                           ((w:num->(idx->num)#(idx->num)) i))`;
                 `{i:num | i < n}`] ABSOLUTE_VALUE_RING_PRODUCT) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LOG_PRODUCT o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum {i:num | i < n} (\i. rh_graded_score (a:(A)rh_graded)
    ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) ((w:num->(idx->num)#(idx->num)) i)) + eta_r -
    rh_graded_score (b:(A)rh_graded) (w i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[SUM_ADD; SUM_SUB; SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  MP_TAC(INST_TYPE [`:num`,`:K`] (ISPECL [`k:A ring`; `b:(A)rh_graded`] RH_GRADED_DIAGONAL_SCORE_ITERATE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `{i:num | i < n}`) THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(MP_TAC o SPEC `w:num->(idx->num)#(idx->num)`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:num`,`:K`] (SPEC_ALL RH_GRADED_DIAGONAL_SCORE_ITERATE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `{i:num | i < n}`) THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(MP_TAC o SPEC `\i. (r:(idx->num)#(idx->num)->(idx->num)#(idx->num))
                                  ((w:num->(idx->num)#(idx->num)) i)`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_graded_x (b:(A)rh_graded)`; `rh_graded_i (b:(A)rh_graded)`;
                 `rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                 `r:(idx->num)#(idx->num)->(idx->num)#(idx->num)`]
         RH_GRADED_ADD_HOM_ITERATE) THEN
  ASM_REWRITE_TAC[GSYM rh_graded_degrees] THEN
  DISCH_THEN(MP_TAC o SPECL [`{i:num | i < n}`; `w:num->(idx->num)#(idx->num)`] o
             CONJUNCT2) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n (e:(idx->num)#(idx->num))` THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let RH_GRADED_PRESSURE_DIAGONAL = prove
 (`!(k:A ring) v P a b r u eta_r.
       rh_plane_price k v P /\
       rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
       BIJ r (rh_graded_degrees b) (rh_graded_degrees a) /\
       (!d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
              ==> r (rh_graded_deg_add d e) = rh_graded_deg_add (r d) (r e)) /\
       rh_view_pure k (rh_graded_degree_view a)
         (\c. u (rh_graded_decode a c)) /\
       (!s d e. d IN rh_graded_degrees b /\ e IN rh_graded_degrees b
                ==> (rh_graded_deg_rel b s d e <=>
                     rh_graded_deg_rel a s (r d) (r e))) /\
       rh_view_le (rh_view_center (rh_graded_label b))
                  (rh_view_center (rh_graded_label a)) /\
       (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
              ==> rh_graded_coeff b l e =
                  ring_mul k (rh_graded_coeff a l (r e)) (u (r e))) /\
       (!e. e IN rh_graded_degrees b /\ ~(u (r e) = ring_0 k)
            ==> rh_graded_score b e + log (v (u (r e))) <=
                rh_graded_score a (r e) + eta_r)
       ==> lib_ereal_le (rh_graded_pressure k b P)
             (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN rh_graded_l (b:(A)rh_graded) ==> x IN rh_graded_l (a:(A)rh_graded)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n e. e IN rh_graded_degrees (b:(A)rh_graded)
          ==> ?E. BIJ E (rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n e) (rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a) (rh_graded_i a) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e)) /\
                  !z. z IN rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n e
                      ==> ixfst (E z) = ixfst z /\
                          !i. i < n
                              ==> rh_graded_decode a (ixapp {j | j < n} (ixsnd (E z)) i) =
                                  (r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (rh_graded_decode b (ixapp {j | j < n} (ixsnd z) i))`
  (LABEL_TAC "E") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_DIAGONAL_REINDEX_MAP];
    ALL_TAC] THEN
  UNDISCH_THEN `rh_graded_l (b:(A)rh_graded) = rh_graded_l (a:(A)rh_graded)` (K ALL_TAC) THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN rh_graded_degrees (b:(A)rh_graded)
        ==> (r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) d IN rh_graded_degrees (a:(A)rh_graded)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l dd. l IN rh_graded_l (a:(A)rh_graded) /\ dd IN rh_graded_degrees a
            ==> rh_graded_coeff a l dd IN ring_carrier (k:A ring)) /\
    (!dd. dd IN rh_graded_degrees a ==> (u:(idx->num)#(idx->num)->A) dd IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[rh_graded_degrees; rh_graded]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rh_graded_degree_view (a:(A)rh_graded)`;
                   `\c. (u:(idx->num)#(idx->num)->A) (rh_graded_decode (a:(A)rh_graded) c)`;
                   `rh_graded_code (a:(A)rh_graded) dd`]
           RH_VIEW_PURE_IN_CARRIER_LEMMA) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; FUN_IN_IMAGE; RH_GRADED_PRES_DECODE_CODE];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `e:(idx->num)#(idx->num)`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_GRADED_EREAL_LE_ADD THEN
  MATCH_MP_TAC RH_GRADED_LE_PRESSURE THEN
  MAP_EVERY EXISTS_TAC [`v:A->real`; `n:num`; `(r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!z i. z IN rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n e /\ i < n
          ==> rh_graded_decode (b:(A)rh_graded) (ixapp {j | j < n} (ixsnd z) i) IN
              rh_graded_degrees b /\
              ixapp {j | j < n} (ixfst z) i IN rh_graded_l b /\
              ixapp {j | j < n} (ixfst z) i IN rh_graded_l (a:(A)rh_graded)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_PRES_INDICES_LETTER];
    ALL_TAC] THEN
  REMOVE_THEN "E" (MP_TAC o SPECL [`n:num`; `e:(idx->num)#(idx->num)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rh_bot_le (rh_graded_cost (k:A ring) (b:(A)rh_graded) P n e)
      (rh_bot_add (rh_graded_cost k (a:(A)rh_graded) P n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e))
         (SOME (rh_graded_score a (r e) + &n * eta_r - rh_graded_score b e)))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_GRADED_COST_EQ] THEN
    STRUCT_CASES_TAC(ISPEC `rh_graded_cost (k:A ring) (a:(A)rh_graded) P n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e)`
                           (cases "option")) THEN
    REWRITE_TAC[RH_BOT_ADD; RH_BOT_LE] THEN REAL_ARITH_TAC] THEN
  REWRITE_TAC[rh_graded_cost] THEN
  SUBGOAL_THEN
   `rh_price_cost (k:A ring) P (rh_graded_sector_view (b:(A)rh_graded) n e) (rh_graded_sector k b n e) =
    rh_price_cost k P (rh_graded_sector_view (b:(A)rh_graded) n e) (\z. ring_mul (k:A ring) (rh_graded_sector k (a:(A)rh_graded) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e) ((E:idx->idx) z))
        (ring_product k {i:num | i < n}
          (\i. (u:(idx->num)#(idx->num)->A) ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (rh_graded_decode (b:(A)rh_graded) (ixapp {j:num | j < n} (ixsnd z) i))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN
    ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER] THEN
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN REWRITE_TAC[rh_graded_sector] THEN
    TRANS_TAC EQ_TRANS `ring_product (k:A ring) {i:num | i < n} (\i. ring_mul k (rh_graded_coeff
      (a:(A)rh_graded) (ixapp {j:num | j < n} (ixfst z) i)
      ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (rh_graded_decode (b:(A)rh_graded) (ixapp
      {j:num | j < n} (ixsnd z) i)))) ((u:(idx->num)#(idx->num)->A) (r (rh_graded_decode b (ixapp
      {j:num | j < n} (ixsnd z) i)))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_le (rh_view_comap (rh_view_carrier (rh_graded_sector_view (b:(A)rh_graded) n e)) (tr_tensor_layout_view (rh_graded_word_layout (b:(A)rh_graded) n e)) ixsnd) (rh_graded_sector_view (b:(A)rh_graded) n e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_GRADED_SECTOR_VIEW_EQ;
     RH_VIEW_REL_PROD];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOT_LE_TRANS THEN
  EXISTS_TAC
   `rh_bot_add (rh_price_cost (k:A ring) P (rh_graded_sector_view (b:(A)rh_graded) n e) (\z. rh_graded_sector (k:A ring) (a:(A)rh_graded) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e) ((E:idx->idx) z)))
               (rh_price_cost k P (tr_tensor_layout_view (rh_graded_word_layout (b:(A)rh_graded) n e)) (\c. ring_product (k:A ring) {i:num | i < n} (\i. (u:(idx->num)#(idx->num)->A) ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (rh_graded_decode (b:(A)rh_graded) (ixapp {j:num | j < n} c i))))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                   `rh_graded_sector_view (b:(A)rh_graded) n e`; `tr_tensor_layout_view (rh_graded_word_layout (b:(A)rh_graded) n e)`; `ixsnd`; `(\z. rh_graded_sector (k:A ring) (a:(A)rh_graded) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e) ((E:idx->idx) z))`; `(\c. ring_product (k:A ring) {i:num | i < n} (\i. (u:(idx->num)#(idx->num)->A) ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) (rh_graded_decode (b:(A)rh_graded) (ixapp {j:num | j < n} c i)))))`]
           RH_GRADED_COST_DIAG) THEN
    ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; TR_TENSOR_LAYOUT_REL_VIEW; RH_GRADED_WORD_LAYOUT_FMT;
      RH_GRADED_DIAGONAL_WORD_CODES_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices;
      TR_BASIC_IXPROD_FST_SND; TR_TENSOR_LAYOUT_SEPARATES_VIEW; rh_graded_sector; RING_PRODUCT];
    MATCH_MP_TAC RH_BOT_LE_ADD2 THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RH_GRADED_DIAGONAL_U_COST THEN
      EXISTS_TAC `v:A->real` THEN
      ASM_REWRITE_TAC[]]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_graded_sector_view (a:(A)rh_graded) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e)`; `rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b) (rh_graded_i b) n e`; `E:idx->idx`;
                 `rh_graded_sector (k:A ring) (a:(A)rh_graded) n ((r:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e)`]
         RH_PRICE_COST_COMAP_EQUIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_sector; RING_PRODUCT] THEN
    ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_PRICE_COST_MONO THEN EXISTS_TAC `v:A->real` THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_sector;
    RING_PRODUCT] THEN CONJ_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_COMAP; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; BIJ; INJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; BIJ; INJ; RH_GRADED_PRES_SECTOR_VIEW_REL]);;
