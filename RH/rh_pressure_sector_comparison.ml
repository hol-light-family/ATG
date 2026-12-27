(* ========================================================================= *)
(* The price comparison for a local transformation. The cost of the          *)
(* expanded output bounds m copies of a target sector cost                   *)
(* (RH_GRADED_TRANSFORM_COST_OUTPUT), each piece costs at most a source      *)
(* sector (RH_GRADED_TRANSFORM_COST_PIECE), a near-optimal source sector     *)
(* is picked by the price bound on sums (RH_GRADED_TRANSFORM_PICK), and      *)
(* the limit gives the pressure comparison (RH_GRADED_TRANSFORM_PRESSURE).   *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_transform.ml,                             *)
(* RH/rh_pressure_sector_rate.ml, RH/rh_price_view_sum.ml).                  *)
(*  - m copies of a cost are rh_bot_sum over i < m of the constant (as in    *)
(*    Tensor/rh_price_view_api.ml); the set t of RH_GRADED_TRANSFORM_PICK is *)
(*    a finite nonempty set of degrees of a; its size is CARD t (positive,   *)
(*    so the HOL log is used); the length m times n is cast to the reals     *)
(*    as a product, &(m * n).                                                *)
(*  - RH_GRADED_TRANSFORM_PIECE_PURE and RH_GRADED_TRANSFORM_SITES are       *)
(*    internal lemmas.                                                       *)
(*  - The hypotheses: a plane price (rh_plane_price), valid arrays           *)
(*    (rh_graded), a valid transform (rh_graded_transform), degrees of the   *)
(*    arrays.                                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_count.ml";;
needs "RH/rh_pressure_sector_rate.ml";;
needs "RH/rh_pressure_sector_transform.ml";;
needs "RH/rh_price_view_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_TRANSFORM_DST_VIEW_CARRIER = prove
 (`!(k:A ring) v a b eta_r TR m n e.
        rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b
        ==> rh_view_carrier (rh_graded_transform_dst_view b TR m n e) =
            rh_graded_transform_dst b TR m n e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]) THEN
  ASM_SIMP_TAC[rh_graded_transform_dst_view; rh_graded_transform_dst; rh_graded_transform_extra;
    rh_graded_transform_extra_layout; RH_VIEW_REL_PROD; RH_VIEW_REL_POW; TR_TENSOR_LAYOUT_REL_VIEW;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_ATOM;
    RH_GRADED_WORD_LAYOUT_FMT; FINITE_IMAGE; TR_BASIC_FINITE_IXPOW]);;

let RH_GRADED_TRANSFORM_FINITE_DST = prove
 (`!(b:(A)rh_graded) TR m n e.
        FINITE (rh_graded_l b) /\ FINITE (rh_graded_x b) /\
        FINITE (rh_graded_i b) /\ e IN rh_graded_degrees b
        ==> FINITE (rh_graded_transform_dst b TR m n e)`,
  ASM_SMT_TAC[rh_graded_transform_dst; rh_graded_transform_extra; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXPOW; FINITE_IMAGE; RH_GRADED_WORD_LAYOUT_FMT; TR_TENSOR_LAYOUT_FINITE]);;

let RH_GRADED_TRANSFORM_ATTACH_IN = prove
 (`!(b:(A)rh_graded) TR m n e x.
        x IN ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                      (rh_graded_i b) n e) m
        ==> rh_graded_transform_attach TR m n x IN
            rh_graded_transform_dst b TR m n e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> ixfst (ixapp {j:num | j < m} x j) IN ixpow (rh_graded_l (b:(A)rh_graded)) n /\
            ixsnd (ixapp {j:num | j < m} x j) IN
            rh_graded_word_codes (rh_graded_x b) (rh_graded_i b) n e`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{j:num | j < m}`;
       `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                  (rh_graded_i b) n e`; `x:idx`; `j:num`]
       TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_graded_indices; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < m * n
        ==> ixapp {k:num | k < n} (ixfst (ixapp {j:num | j < m} x (i DIV n)))
                  (i MOD n) IN rh_graded_l (b:(A)rh_graded)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_GRADED_TRANSFORM_BLOCK_DIVMOD) THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_graded_transform_attach; rh_graded_transform_dst; rh_graded_transform_extra;
    TR_BASIC_IXPAIR_IN_IXPROD; ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
    FUN_IN_IMAGE]);;

let RH_GRADED_TRANSFORM_COST_OUTPUT = prove
 (`!(k:A ring) v P a b eta_r TR m n e.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        rh_graded_transform k v a b eta_r TR /\ e IN rh_graded_degrees b
        ==> rh_bot_le (rh_bot_sum {i | i < m} (\i. rh_graded_cost k b P n e))
              (rh_price_cost k P (rh_graded_transform_dst_view b TR m n e)
                 (rh_graded_transform_output k b TR m n e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  REWRITE_TAC[rh_graded_cost] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_graded_sector_view (b:(A)rh_graded) n e`;
                 `rh_graded_sector (k:A ring) (b:(A)rh_graded) n e`; `m:num`]
         RH_PRICE_COST_TPOW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; rh_graded_sector; RING_PRODUCT];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th])] THEN
  ABBREV_TAC `X = ixpow (rh_graded_indices (rh_graded_l (b:(A)rh_graded))
                          (rh_graded_x b) (rh_graded_i b) n e) m` THEN
  SUBGOAL_THEN `FINITE (X:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; RH_GRADED_TRANSFORM_FINITE_INDICES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN X ==> rh_graded_transform_attach (TR:(A)rh_graded_transform) m n x IN
                   rh_view_carrier (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_TRANSFORM_DST_VIEW_CARRIER; RH_GRADED_TRANSFORM_ATTACH_IN];
    ALL_TAC] THEN
  TRANS_TAC RH_BOT_LE_TRANS `rh_price_cost k (P:plane_price)
    (rh_view_comap X (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e)
    (rh_graded_transform_attach TR m n)) (tr_tensor_tpow k (rh_graded_sector (k:A ring) b n e) m)`
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_COST_MONO THEN EXISTS_TAC `v:A->real` THEN
    ASM_SIMP_TAC[RH_VIEW_REL_POW; RH_GRADED_SECTOR_VIEW_CARRIER;
                 tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[];
      ASM_SMT_TAC[RH_GRADED_TRANSFORM_SECTOR_VIEW_LE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
                 `rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e`;
                 `X:idx->bool`; `rh_graded_transform_attach (TR:(A)rh_graded_transform) m n`;
                 `tr_tensor_tpow k (rh_graded_sector (k:A ring) (b:(A)rh_graded) n e) m`]
         RH_PRICE_COST_COMAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT] THEN
    ASM_SMT_TAC[RH_GRADED_TRANSFORM_DST_VIEW_CARRIER; RH_GRADED_TRANSFORM_FINITE_DST];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(MESON[RH_BOT_LE_REFL] `x = y ==> rh_bot_le x y`) THEN
  MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN
  ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DST_VIEW_CARRIER] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y IN IMAGE (rh_graded_transform_attach (TR:(A)rh_graded_transform) m n) X`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC o REWRITE_RULE[IN_IMAGE]) THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_PUSH_INJECTIVE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT] THEN
      ASM_SMT_TAC[RH_GRADED_TRANSFORM_ATTACH_INJECTIVE];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RH_GRADED_TRANSFORM_OUTPUT_ATTACH];
    ASM_SMT_TAC[RH_VIEW_PUSH_OF_NOT_MEM; RH_GRADED_TRANSFORM_MEM_RANGE_ATTACH]]);;

let RH_GRADED_TRANSFORM_PULL_LE = prove
 (`!(k:A ring) v a b eta_r TR m n e d i.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ d IN rh_graded_degrees a /\ i < m * n
        ==> rh_view_le
              (rh_view_comap
                 (rh_view_carrier
                    (rh_view_prod (rh_graded_sector_view a (m * n) d)
                       (tr_tensor_layout_view (rh_graded_transform_extra_layout b TR m n e))))
                 (rh_view_prod (rh_view_center (rh_graded_label a))
                    (rh_view_prod (rh_graded_degree_view a)
                       (rh_view_prod (rh_graded_degree_view b)
                          (rh_view_atom (rh_graded_transform_s TR)
                                        (rh_graded_transform_q TR)))))
                 (\w. ixpair (ixapp {j:num | j < m * n} (ixfst (ixfst w)) i)
                        (ixpair (ixapp {j:num | j < m * n} (ixsnd (ixfst w)) i)
                          (ixpair (ixapp {k:num | k < n}
                                     (ixapp {j:num | j < m} (ixfst (ixsnd w)) (i DIV n))
                                     (i MOD n))
                                  (ixapp {j:num | j < m * n} (ixsnd (ixsnd w)) i)))))
              (rh_view_prod (rh_graded_sector_view a (m * n) d)
                 (tr_tensor_layout_view (rh_graded_transform_extra_layout b TR m n e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_GRADED_TRANSFORM_BLOCK_DIVMOD) THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2`; `w:idx`; `w':idx`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `rh_view_rel
     (rh_view_prod (rh_graded_sector_view (a:(A)rh_graded) (m * n) d)
       (tr_tensor_layout_view (rh_graded_transform_extra_layout (b:(A)rh_graded) TR m n e)))
     s w w'` THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_PROD_PAIR; rh_graded_sector_view; RH_VIEW_REL_POW;
    RH_VIEW_REL_COMAP; TR_TENSOR_LAYOUT_REL_VIEW; rh_graded_transform_extra_layout;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_ATOM; FINITE_IMAGE;
    TR_BASIC_FINITE_IXPOW] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_VIEW; RH_GRADED_VIEW_WORD_LAYOUT; RH_VIEW_REL_COMAP;
     RH_VIEW_REL_POW];
    REWRITE_TAC[RH_VIEW_REL_ATOM] THEN
    SUBGOAL_THEN
     `IMAGE (rh_graded_transform_g (TR:(A)rh_graded_transform)) (rh_graded_l (b:(A)rh_graded))
      SUBSET rh_graded_transform_q TR`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      FIRST_ASSUM(ACCEPT_TAC o el 4 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow];
      ASM_SMT_TAC[]]]);;

let RH_GRADED_TRANSFORM_PIECE_PURE = prove
 (`!(k:A ring) v a b eta_r TR m n e d.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ d IN rh_graded_degrees a
        ==> rh_view_pure (subring_generated k (rh_graded_transform_rs TR))
              (rh_view_prod (rh_graded_sector_view a (m * n) d)
                 (tr_tensor_layout_view (rh_graded_transform_extra_layout b TR m n e)))
              (\w. ring_product k {i | i < m * n}
                     (\i. rh_graded_transform_u TR
                            (ixapp {j | j < m * n} (ixfst (ixfst w)) i)
                            (rh_graded_decode a
                               (ixapp {j | j < m * n} (ixsnd (ixfst w)) i))
                            (rh_graded_transform_deg b m n (ixsnd w) i)
                            (ixapp {j | j < m * n} (ixsnd (ixsnd w)) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < m * n
        ==> rh_view_pure (subring_generated (k:A ring) (rh_graded_transform_rs TR))
              (rh_view_prod (rh_graded_sector_view (a:(A)rh_graded) (m * n) d)
                 (tr_tensor_layout_view
                    (rh_graded_transform_extra_layout (b:(A)rh_graded) TR m n e)))
              (\w. rh_graded_transform_u TR
                     (ixapp {j | j < m * n} (ixfst (ixfst w)) i)
                     (rh_graded_decode a (ixapp {j | j < m * n} (ixsnd (ixfst w)) i))
                     (rh_graded_transform_deg b m n (ixsnd w) i)
                     (ixapp {j | j < m * n} (ixsnd (ixsnd w)) i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o el 6 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]) THEN
    MP_TAC(ISPECL
     [`subring_generated (k:A ring) (rh_graded_transform_rs TR)`;
      `rh_view_prod (rh_view_center (rh_graded_label (a:(A)rh_graded)))
         (rh_view_prod (rh_graded_degree_view a)
            (rh_view_prod (rh_graded_degree_view (b:(A)rh_graded))
               (rh_view_atom (rh_graded_transform_s (TR:(A)rh_graded_transform))
                             (rh_graded_transform_q TR))))`;
      `rh_view_prod (rh_graded_sector_view (a:(A)rh_graded) (m * n) d)
         (tr_tensor_layout_view
            (rh_graded_transform_extra_layout (b:(A)rh_graded) TR m n e))`;
      `\z. rh_graded_transform_u (TR:(A)rh_graded_transform) (ixfst z)
             (rh_graded_decode (a:(A)rh_graded) (ixfst (ixsnd z)))
             (rh_graded_decode (b:(A)rh_graded) (ixfst (ixsnd (ixsnd z))))
             (ixsnd (ixsnd (ixsnd z)))`;
      `\w. ixpair (ixapp {j:num | j < m * n} (ixfst (ixfst w)) i)
             (ixpair (ixapp {j:num | j < m * n} (ixsnd (ixfst w)) i)
               (ixpair (ixapp {k:num | k < n}
                          (ixapp {j:num | j < m} (ixfst (ixsnd w)) (i DIV n))
                          (i MOD n))
                       (ixapp {j:num | j < m * n} (ixsnd (ixsnd w)) i)))`]
     RH_VIEW_PURE_PULL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[RH_GRADED_TRANSFORM_PULL_LE];
      REWRITE_TAC[TR_BASIC_IXPAIR; rh_graded_transform_deg]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) (rh_graded_transform_rs TR)`;
    `rh_view_prod (rh_graded_sector_view (a:(A)rh_graded) (m * n) d)
       (tr_tensor_layout_view
          (rh_graded_transform_extra_layout (b:(A)rh_graded) TR m n e))`;
    `{i:num | i < m * n}`;
    `\i w. rh_graded_transform_u (TR:(A)rh_graded_transform)
             (ixapp {j | j < m * n} (ixfst (ixfst w)) i)
             (rh_graded_decode (a:(A)rh_graded)
                (ixapp {j | j < m * n} (ixsnd (ixfst w)) i))
             (rh_graded_transform_deg (b:(A)rh_graded) m n (ixsnd w) i)
             (ixapp {j | j < m * n} (ixsnd (ixsnd w)) i)`]
   RH_VIEW_PURE_PROD) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_VIEW_PURE_CONGR) th)) THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[RING_PRODUCT_SUBRING_GENERATED_GEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RH_VIEW_PURE_IN_CARRIER_LEMMA]);;

let RH_GRADED_TRANSFORM_EXTRA_LAYOUT_FMT = prove
 (`!(b:(A)rh_graded) TR m n e.
        FINITE (rh_graded_l b) /\ FINITE (rh_graded_x b) /\
        FINITE (rh_graded_i b) /\ e IN rh_graded_degrees b
        ==> tr_tensor_layout_fmt (rh_graded_transform_extra_layout b TR m n e) =
            rh_graded_transform_extra b TR m n e`,
  ASM_SMT_TAC[rh_graded_transform_extra; rh_graded_transform_extra_layout;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_POW; TR_TENSOR_LAYOUT_REL_ATOM;
    RH_GRADED_WORD_LAYOUT_FMT; FINITE_IMAGE; TR_BASIC_FINITE_IXPOW]);;

let RH_GRADED_TRANSFORM_COST_PIECE = prove
 (`!(k:A ring) v P a b eta_r TR m n e d.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        rh_graded_transform k v a b eta_r TR /\ e IN rh_graded_degrees b /\
        d IN rh_graded_degrees a
        ==> rh_bot_le
              (rh_price_cost k P (rh_graded_transform_dst_view b TR m n e)
                 (rh_graded_transform_piece k a b TR m n e d))
              (rh_graded_cost k a P (m * n) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price; rh_price]; ALL_TAC] THEN
  MP_TAC(ASSUME `rh_graded_transform (k:A ring) v (a:(A)rh_graded) b eta_r TR`) THEN
  REWRITE_TAC[rh_graded_transform] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_cost; rh_graded_transform_dst_view] THEN
  MATCH_MP_TAC RH_PRICE_COST_KERNEL_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`v:A->real`; `rh_graded_transform_rs (TR:(A)rh_graded_transform)`;
    `\x. ixfun {i:num | i < m * n}
           (\i. rh_graded_transform_f (TR:(A)rh_graded_transform)
                  (ixapp {j:num | j < m * n} (ixfst x) i))`;
    `\w. ring_product (k:A ring) {i:num | i < m * n}
           (\i. rh_graded_transform_u (TR:(A)rh_graded_transform)
                  (ixapp {j | j < m * n} (ixfst (ixfst w)) i)
                  (rh_graded_decode (a:(A)rh_graded)
                     (ixapp {j | j < m * n} (ixsnd (ixfst w)) i))
                  (rh_graded_transform_deg (b:(A)rh_graded) m n (ixsnd w) i)
                  (ixapp {j | j < m * n} (ixsnd (ixsnd w)) i))`] THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_FINITE; RH_GRADED_SECTOR_VIEW_CARRIER;
               RH_VIEW_REL_POW; TR_BASIC_FINITE_IXPOW; rh_graded_sector;
               RING_PRODUCT]  THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:idx` THEN DISCH_TAC THEN SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[RH_GRADED_TRANSFORM_INDICES_LETTER];
    REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RH_VIEW_REL_IN) THEN
    ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_POW] THEN
    SUBGOAL_THEN
     `!x. x IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                                 (rh_graded_i a) (m * n) d
          ==> ixfun {i:num | i < m * n}
                (\i. rh_graded_transform_f (TR:(A)rh_graded_transform)
                       (ixapp {j:num | j < m * n} (ixfst x) i)) IN
              ixpow (rh_graded_l (b:(A)rh_graded)) (m * n)`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [X_GEN_TAC `x':idx` THEN DISCH_TAC THEN SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI;
        FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_GRADED_TRANSFORM_INDICES_LETTER];
      ALL_TAC] THEN
    SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; rh_graded_sector_view; RH_VIEW_REL_PROD;
      RH_VIEW_REL_POW];
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_PIECE_PURE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN rh_graded_transform_extra (b:(A)rh_graded) TR m n e` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_TRANSFORM_EXTRA_LAYOUT_FMT];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_transform_piece; TR_BASIC_IXPAIR; RING_SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `m * n:num`; `d:(idx->num)#(idx->num)`; `x:idx`]
         RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(ixfun {i:num | i < m * n}
       (\i. rh_graded_transform_f (TR:(A)rh_graded_transform)
              (ixapp {j:num | j < m * n} (ixfst x) i)) = y) <=>
    (!i. i < m * n
         ==> rh_graded_transform_f TR (ixapp {j:num | j < m * n} (ixfst x) i) =
             ixapp {j:num | j < m * n} y i)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`{j:num | j < m * n}`; `\j:num. rh_graded_l (b:(A)rh_graded)`;
                   `y:idx`] TR_BASIC_IXFUN_IXAPP) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[rh_graded_transform_term] THEN
  MATCH_MP_TAC RING_PRODUCT_MUL THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees];
    MATCH_MP_TAC RH_GRADED_TRANSFORM_U_IN THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`; `a:(A)rh_graded`; `b:(A)rh_graded`;
                          `eta_r:real`] THEN
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DEG_IN] THEN
    MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_COPY) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let RH_GRADED_TRANSFORM_SUPP_PROD_LE = prove
 (`!(V:(S)view) W s.
        rh_view_supp V SUBSET s /\ rh_view_supp W SUBSET s
        ==> rh_view_supp (rh_view_prod V W) SUBSET s`,
  MESON_TAC[RH_VIEW_SUPP_PROD; UNION_SUBSET; SUBSET_TRANS]);;

let RH_GRADED_TRANSFORM_SUPP_POW_LE = prove
 (`!(V:(S)view) n s.
        rh_view_supp V SUBSET s ==> rh_view_supp (rh_view_pow V n) SUBSET s`,
  MESON_TAC[RH_VIEW_SUPP_POW; SUBSET_TRANS]);;

let RH_GRADED_TRANSFORM_SUPP_COMAP_LE = prove
 (`!(V:(S)view) Y r s.
        rh_view_supp V SUBSET s ==> rh_view_supp (rh_view_comap Y V r) SUBSET s`,
  MESON_TAC[RH_VIEW_SUPP_COMAP; SUBSET_TRANS]);;

let RH_GRADED_TRANSFORM_SUPP_ATOM_LE = prove
 (`!(s0:S) D s. s0 IN s ==> rh_view_supp (rh_view_atom s0 D) SUBSET s`,
  ASM_SMT_TAC[RH_VIEW_SUPP_ATOM]);;

let RH_GRADED_TRANSFORM_SITES = prove
 (`!(k:A ring) v a b eta_r TR.
        rh_graded k b /\ rh_graded_transform k v a b eta_r TR
        ==> ?S. FINITE S /\ ~(S = {}) /\
                !m n e. e IN rh_graded_degrees b
                        ==> rh_view_supp (rh_graded_transform_dst_view b TR m n e)
                            SUBSET S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  EXISTS_TAC
   `rh_view_supp (rh_graded_transform_b (TR:(A)rh_graded_transform)) UNION
    rh_view_supp (rh_graded_degree_view (b:(A)rh_graded)) UNION
    {rh_graded_transform_s TR}` THEN
  REWRITE_TAC[FINITE_UNION; RH_VIEW_FINITE_SUPP; FINITE_SING] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_transform_dst_view; rh_graded_transform_extra_layout;
    TR_TENSOR_LAYOUT_VIEW_PROD; TR_TENSOR_LAYOUT_VIEW_POW; TR_TENSOR_LAYOUT_VIEW_ATOM;
    FINITE_IMAGE; TR_BASIC_FINITE_IXPOW; RH_GRADED_VIEW_WORD_LAYOUT] THEN
  REPEAT((MATCH_MP_TAC RH_GRADED_TRANSFORM_SUPP_PROD_LE THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC RH_GRADED_TRANSFORM_SUPP_POW_LE ORELSE
         MATCH_MP_TAC RH_GRADED_TRANSFORM_SUPP_COMAP_LE ORELSE
         MATCH_MP_TAC RH_GRADED_TRANSFORM_SUPP_ATOM_LE) THEN
  SET_TAC[]);;

let RH_GRADED_TRANSFORM_PICK = prove
 (`!(k:A ring) v P a b eta_r TR.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        rh_graded_transform k v a b eta_r TR
        ==> ?w. !m n e t.
                  0 < m /\ 0 < n /\ e IN rh_graded_degrees b /\
                  rh_graded_sector_nonzero k b n e /\
                  FINITE t /\ ~(t = {}) /\ t SUBSET rh_graded_degrees a /\
                  (!d. d IN rh_graded_degrees a /\
                       rh_graded_transform_live k a b TR m n e d ==> d IN t)
                  ==> ?d. d IN t /\ rh_graded_sector_nonzero k a (m * n) d /\
                          rh_graded_rate k b P n e - eta_r -
                          w * (log (&(CARD t)) / &(m * n)) <=
                          rh_graded_rate k a P (m * n) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_SITES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real^2->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tr_tensor_flat_width (S:real^2->bool)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  SUBGOAL_THEN `rh_price (k:A ring) tr_tensor_flat_width v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_plane_price]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_flex_price (k:A ring) v (P:plane_price)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_price]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_DST_VIEW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_flat_width`; `v:A->real`; `P:plane_price`;
                 `rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e`;
                 `t:(idx->num)#(idx->num)->bool`; `S:real^2->bool`;
                 `\d. rh_graded_transform_piece (k:A ring) (a:(A)rh_graded)
                        (b:(A)rh_graded) TR m n e d`]
         RH_PRICE_COST_EXISTS_TERM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_TRANSFORM_FINITE_DST; rh_graded_transform_piece; RING_SUM];
    DISCH_THEN(X_CHOOSE_THEN `d:(idx->num)#(idx->num)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `d IN rh_graded_degrees (a:(A)rh_graded)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_price_cost k (P:plane_price)
      (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e)
      (\x. ring_sum k t
             (\j. rh_graded_transform_piece (k:A ring) (a:(A)rh_graded) b TR m n e j x)) =
    rh_price_cost k P (rh_graded_transform_dst_view b TR m n e)
      (rh_graded_transform_output k b TR m n e)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR; RH_GRADED_TRANSFORM_OUTPUT_EQ_SUM];
    ALL_TAC] THEN
  EXISTS_TAC `d:(idx->num)#(idx->num)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_COST_OUTPUT) THEN
  ASM_SIMP_TAC[RH_GRADED_COST_EQ; rh_bot_sum; distinctness "option"; rh_bot_unbot; SUM_CONST;
    FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_BOT_LE_TRANS o CONJ th)) THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_COST_PIECE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `rh_price_cost (k:A ring) (P:plane_price)
                  (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e)
                  (rh_graded_transform_piece k (a:(A)rh_graded) b TR m n e d)`
         (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[rh_bot_add; RH_GRADED_BOT_LE_SOME] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_graded_transform_live (k:A ring) a b TR m n e d` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_GRADED_TRANSFORM_LIVE THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`; `eta_r:real`] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `!y. y IN rh_graded_transform_dst (b:(A)rh_graded) TR m n e
          ==> rh_graded_transform_piece (k:A ring) (a:(A)rh_graded) b TR m n e d y =
              ring_0 k`
    THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN
     `rh_price_cost k (P:plane_price)
        (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e)
        (rh_graded_transform_piece (k:A ring) (a:(A)rh_graded) b TR m n e d) = NONE`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `rh_price_cost k (P:plane_price)
          (rh_graded_transform_dst_view (b:(A)rh_graded) TR m n e) (\x:idx. ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RH_PRICE_VIEW_API_COST_CONGR THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RH_PRICE_COST_ZERO]];
      ASM_REWRITE_TAC[distinctness "option"]];
    ALL_TAC] THEN
    MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_SCORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `0 < m * n` ASSUME_TAC THENL [ASM_SIMP_TAC[LT_MULT]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_GRADED_COST_LOWER_IFF] THEN
  TRANS_TAC RH_BOT_LE_TRANS `SOME (a':real)` THEN
  ASM_REWRITE_TAC[RH_GRADED_BOT_LE_SOME] THEN
  SUBGOAL_THEN `~(&(m * n) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `~(N = &0) ==> N * (r - e - w * (L / N)) - s =
                                         N * r - N * e - w * L - s`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_MUL]) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC);;

let RH_GRADED_TRANSFORM_LIMIT_LE = prove
 (`!(c:num->real) n x w p.
        0 < n /\ (c ---> &0) sequentially /\
        (!m. 0 < m ==> x - w * c (m * n) <= p)
        ==> x <= p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `E = (x - p) / (abs w + &1)` THEN
  SUBGOAL_THEN `&0 < E /\ E * (abs w + &1) = x - p` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `E:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(N + 1) * n`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL
   [TRANS_TAC LE_TRANS `N + 1` THEN CONJ_TAC THENL
     [ARITH_TAC; ONCE_REWRITE_TAC[MULT_SYM] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `N + 1 = 1 * (N + 1)`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN `w * c ((N + 1) * n) <= abs w * E` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs(w * c ((N + 1) * n))` THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    ASM_SMT_TAC[]]);;

let RH_GRADED_TRANSFORM_PRESSURE = prove
 (`!(k:A ring) v P a b eta_r TR.
        rh_plane_price k v P /\ rh_graded k a /\ rh_graded k b /\
        rh_graded_transform k v a b eta_r TR
        ==> lib_ereal_le (rh_graded_pressure k b P)
              (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  MATCH_MP_TAC RH_GRADED_PRESSURE_LE THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `e:(idx->num)#(idx->num)`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_GRADED_EREAL_LE_ADD THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_PICK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:real`) THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE {x | ~(FST (D:(idx->num)#(idx->num)) x = 0)} /\
    FINITE {i | ~(SND (D:(idx->num)#(idx->num)) i = 0)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC `rh_graded_x (a:(A)rh_graded)`;
      EXISTS_TAC `rh_graded_i (a:(A)rh_graded)`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `D IN rh_graded_degrees (a:(A)rh_graded)` THEN
    REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `D:(idx->num)#(idx->num)` RH_GRADED_COUNT_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:num` (X_CHOOSE_THEN `k1:num` (LABEL_TAC "card"))) THEN
  SUBGOAL_THEN
   `!N. rh_graded_deg_iic (rh_graded_deg_nsmul N (D:(idx->num)#(idx->num))) SUBSET
        rh_graded_degrees (a:(A)rh_graded)`
  ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `D IN rh_graded_degrees (a:(A)rh_graded)` THEN
    REWRITE_TAC[SUBSET; rh_graded_deg_iic; rh_graded_deg_nsmul; IN_ELIM_THM;
                rh_graded_degrees; rh_graded_degs] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. 0 < m
        ==> lib_ereal_le
              (lib_ereal (rh_graded_rate (k:A ring) b P n e - eta_r -
                          w * (log (&(CARD (rh_graded_deg_iic
                                    (rh_graded_deg_nsmul (m * n)
                                       (D:(idx->num)#(idx->num)))))) / &(m * n))))
              (rh_graded_pressure k a P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `n:num`; `e:(idx->num)#(idx->num)`;
      `rh_graded_deg_iic (rh_graded_deg_nsmul (m * n) (D:(idx->num)#(idx->num)))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REMOVE_THEN "card" (MP_TAC o SPEC `m * n:num`) THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[CARD_CLAUSES];
        ASM_SIMP_TAC[rh_graded_deg_iic; rh_graded_deg_nsmul; IN_ELIM_THM]];
      DISCH_THEN(X_CHOOSE_THEN `d:(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
      TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal (rh_graded_rate (k:A ring) a P (m * n) d)` THEN
      ASM_REWRITE_TAC[LIB_EREAL_LE] THEN
      ASM_SMT_TAC[RH_GRADED_RATE_LE_PRESSURE; LT_MULT]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rh_graded_pressure (k:A ring) a P` LIB_EREAL_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIB_EREAL_LE] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[LIB_EREAL_LE] THEN ARITH_TAC;
    MATCH_MP_TAC RH_GRADED_TRANSFORM_LIMIT_LE THEN
    MAP_EVERY EXISTS_TAC
     [`\p. log(&(CARD(rh_graded_deg_iic (rh_graded_deg_nsmul p
                        (D:(idx->num)#(idx->num)))))) / &p`;
      `n:num`; `w:real`] THEN
    ASM_SIMP_TAC[RH_GRADED_COUNT] THEN
    ASM_SMT_TAC[LIB_EREAL_LE]]);;
