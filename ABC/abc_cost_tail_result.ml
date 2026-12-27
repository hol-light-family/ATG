(* ========================================================================= *)
(* The tail-saving interface of section 12.1 of the abc paper: the theorem   *)
(* ABC_COST_TAIL_SPEC. The horizontal rank of the stacked tail comes from    *)
(* the common-kernel splitting (few or many selected channels, all labels    *)
(* paid for), the vertical rank from the factorization of each slice; the    *)
(* rectangle estimate and the master-scale arithmetic give the saving        *)
(* n S^180 (the packet aspect loss and the full leg costs included).         *)
(*                                                                           *)
(* Encoding: as in ABC/abc_cost_tail_spec.ml; the theorem holds for every    *)
(* type A of the field.                                                      *)
(* - The auxiliary quantities of the proof are written out as terms          *)
(*   (beta n / 2, 1001 n B, ...). The internal lemmas:                       *)
(*   ABC_COST_TAIL_RESULT_COMMON_RATE, _RATE_WITH_LABELS, _NET (the          *)
(*   master-scale arithmetic), _SPLIT_RELABEL (the common-kernel splitting   *)
(*   of the residue, stated for the labels i < N, transferred to the label   *)
(*   codes Ixn i of the tail tensor) and _RED_CARRIER (residues modulo p     *)
(*   lie in integer_mod_ring p). The proof of ABC_COST_TAIL_SPEC applies     *)
(*   the two rank bounds ABC_COST_RANK_HCUT_TAIL and ABC_COST_RANK_VCUT_TAIL *)
(*   of ABC/abc_cost_tail_cuts.ml and the rectangle estimate                 *)
(*   ABC_COST_UPPER_PRICE_CHEAP_RECTANGLE of ABC/abc_cost_tail_rectangle.ml. *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_tail_spec.ml";;
needs "ABC/abc_cost_tail_rectangle.ml";;
needs "ABC/abc_cost_upper_basic.ml";;
needs "ABC/abc_scale_logs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the master-scale arithmetic, the relabelling of the      *)
(* split from numeric labels to their codes, residues modulo p.              *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_TAIL_RESULT_COMMON_RATE = prove
 (`!sc:real#num.
        abc_scale sc
        ==> (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
            (--(abc_scale_lam sc) * abc_scale_b sc) =
            &(abc_scale_n sc) * (--(abc_scale_s sc pow 185) / &2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_scale_beta; abc_scale_lam; abc_scale_b] THEN
  MP_TAC(SPEC `sc:real#num` ABC_SCALE_S_POS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`abc_scale_s sc`,`S:real`) THEN CONV_TAC REAL_FIELD);;

let ABC_COST_TAIL_RESULT_RATE_WITH_LABELS = prove
 (`!sc:real#num.
        abc_scale sc
        ==> &1001 * &(abc_scale_n sc) * abc_scale_b sc +
            (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
            (--(abc_scale_kappa sc) * abc_scale_b sc) <=
            (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
            (--(abc_scale_lam sc) * abc_scale_b sc)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COST_TAIL_RESULT_COMMON_RATE;
    abc_scale_beta; abc_scale_kappa; abc_scale_b] THEN
  SUBGOAL_THEN `&10 pow 10 <= abc_scale_s sc` MP_TAC THENL
   [ASM_MESON_TAC[abc_scale]; ALL_TAC] THEN
  MP_TAC(SPEC `abc_scale_n sc` REAL_POS) THEN
  SPEC_TAC(`abc_scale_s sc`,`S:real`) THEN
  SPEC_TAC(`&(abc_scale_n sc):real`,`N:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < S /\ &1 <= S /\ &1 <= S - &2002` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!p. &0 <= p /\ b - a = p / &2 ==> a <= b`) THEN
  EXISTS_TAC `N * S pow 185 * (S pow 15 * (S - &2002) - &1)` THEN
  CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE; REAL_SUB_LE] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE_1; REAL_POS]);;

let ABC_COST_TAIL_RESULT_NET = prove
 (`!sc:real#num.
        abc_scale sc
        ==> (&2 * &(abc_scale_n sc) +
             (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
             (--(abc_scale_lam sc) * abc_scale_b sc)) +
            &1 / abc_scale_s sc pow 40 *
            (&1001 * &(abc_scale_n sc) * abc_scale_b sc +
             (&(abc_scale_n sc) * abc_scale_b sc +
              &(abc_scale_n sc) * (abc_scale_cmask sc * abc_scale_b sc))) +
            log(&2) +
            abc_scale_s sc pow 20 * (&(abc_scale_n sc) * abc_scale_s sc pow 5)
            <= --(&(abc_scale_n sc) * abc_scale_s sc pow 180)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_COST_TAIL_RESULT_COMMON_RATE;
    abc_scale_cmask; abc_scale_b] THEN
  SUBGOAL_THEN `&10 pow 10 <= abc_scale_s sc /\ 1 <= abc_scale_n sc`
  MP_TAC THENL [ASM_MESON_TAC[abc_scale]; ALL_TAC] THEN
  SUBGOAL_THEN `log(&2) <= &1` MP_TAC THENL
   [MP_TAC(SPEC `&1` LOG_LE) THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  SPEC_TAC(`log(&2)`,`l2:real`) THEN
  SPEC_TAC(`abc_scale_s sc`,`S:real`) THEN
  SPEC_TAC(`&(abc_scale_n sc):real`,`N:real`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < S /\ &1 <= S /\ &0 <= N` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `S pow 1 <= S pow 5 /\ S pow 160 <= S pow 180 /\ S pow 25 <= S pow 180 /\
    &1 <= S pow 180`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_MONO; REAL_POW_LE_1; ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!p. &0 <= p /\ b - a = p ==> a <= b`) THEN
  EXISTS_TAC
   `N * S pow 180 * (S pow 5 / &2 - &1008) +
    &1002 * N * (S pow 180 - S pow 160) + N * (S pow 180 - S pow 25) +
    &3 * N * (S pow 180 - &1) + (N - l2)` THEN
  CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `&0 < S` THEN CONV_TAC REAL_FIELD] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let ABC_COST_TAIL_RESULT_SPLIT_RELABEL = prove
 (`!(r:A ring) N (Y:K->bool) (X:L->bool) n lam kappa B
    (Delta:num->num->K->L->A) (Delta':idx->num->K->L->A).
        abc_cost_has_split r {i | i < N} Y X n lam kappa B Delta /\
        (!c j y x. c IN ixnums N /\ j < n /\ y IN Y /\ x IN X
                   ==> Delta' c j y x = Delta (abc_cost_data_label c) j y x)
        ==> abc_cost_has_split r (ixnums N) Y X n lam kappa B Delta'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_has_split] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num->K->L->A`
   (X_CHOOSE_THEN `E':num->K->L->A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`\c:idx. (E:num->K->L->A) (abc_cost_data_label c)`;
                        `\c:idx. (E':num->K->L->A) (abc_cost_data_label c)`] THEN
  SUBGOAL_THEN `!c. c IN ixnums N ==> abc_cost_data_label c < N` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; ABC_COST_DATA_LABEL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < N} CROSS (Y:K->bool)`;
                   `X:L->bool`; `ixnums N CROSS (Y:K->bool)`; `X:L->bool`;
                   `exp(--lam * B) * &(CARD(X:L->bool))`;
                   `abc_cost_vcat (E:num->K->L->A)`;
                   `\p:idx#K. (abc_cost_data_label (FST p),SND p)`;
                   `\x:L. x`]
       TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX) THEN
    ASM_SMT_TAC[IN_CROSS; ABC_COST_STACK_RANK_EQ_LEMMA; RMATRIX_REINDEX_COMPONENT;
      ABC_COST_VCAT_APPLY];
    ASM_SMT_TAC[]]);;

let ABC_COST_TAIL_RESULT_RED_CARRIER = prove
 (`!p x. ~(p = 0) ==> x rem &p IN ring_carrier (integer_mod_ring p)`,
  ASM_SMT_TAC[IN_INTEGER_MOD_RING_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The tail saving.                                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_TAIL_SPEC = prove
 (`!(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data) (p:num)
     (res:(A)abc_cost_data_residue)
     (cheap:(real^2)layout->(idx->int)->real->bool) (w:real) (n:num).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res /\
        abc_cost_upper_price (integer_mod_ring p) cheap /\
        abc_cost_upper_price_has_mid (integer_mod_ring p) cheap w n /\
        &2 <= w /\
        CARD (abc_cost_tail_idx (abc_scale_n sc) (ixnums (abc_scale_big_n sc))
                (abc_cost_data_d d) (abc_cost_data_residue_b res)
                (abc_cost_data_residue_v res)) <= n
        ==> cheap
              (tr_tensor_layout_prod
                 (tr_tensor_layout_atom (abc_cost_scene_a (abc_scale_scene sc))
                    (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc)))
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_atom
                       (abc_cost_scene_l (abc_scale_scene sc))
                       (abc_cost_data_dn sc d))
                    (tr_tensor_layout_prod
                       (tr_tensor_layout_atom
                          (abc_cost_scene_m (abc_scale_scene sc))
                          (ixprod (ixnums (abc_scale_big_n sc))
                             (abc_cost_data_dn sc d)))
                       (tr_tensor_layout_atom
                          (abc_cost_scene_t (abc_scale_scene sc))
                          (ixpow (abc_cost_data_residue_v res)
                             (abc_scale_n sc))))))
              (abc_cost_tail_tensor (integer_mod_ring p) (abc_scale_n sc)
                 (abc_cost_data_residue_v res) (abc_cost_data_residue_b res)
                 (abc_scale_beta sc) (abc_cost_data_minus d)
                 (abc_cost_data_plus d)
                 (\c j. abc_transport_red p
                          (abc_cost_data_r d (abc_cost_data_label c) j))
                 (abc_cost_data_residue_fminus res)
                 (\c j. abc_cost_data_residue_fplus res
                          (abc_cost_data_label c) j))
              (dist(abc_cost_scene_l (abc_scale_scene sc),
                    abc_cost_scene_m (abc_scale_scene sc)) *
               log(&(CARD (abc_cost_data_dn sc d))) +
               dist(abc_cost_scene_a (abc_scale_scene sc),
                    abc_cost_scene_t (abc_scale_scene sc)) *
               log(&(CARD (ixpow (abc_cost_data_residue_b res)
                                 (abc_scale_n sc)))) -
               &(abc_scale_n sc) * abc_scale_s sc pow 180)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_cost_data]) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_cost_data_residue]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ixnums (abc_scale_big_n sc)
        ==> abc_cost_data_label c < abc_scale_big_n sc`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; ABC_COST_DATA_LABEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN abc_cost_data_d (d:(A,num)abc_cost_data)
         ==> abc_cost_data_minus d x IN abc_cost_data_minus_set d /\
             abc_cost_data_plus d x IN abc_cost_data_plus_set d) /\
    (!i j y x. i IN ixnums (abc_scale_big_n sc) /\ j < abc_scale_n sc /\
               y IN abc_cost_data_d d /\ x IN abc_cost_data_d d
               ==> abc_transport_red p
                     (abc_cost_data_r d (abc_cost_data_label i) j) y x IN
                   ring_carrier (integer_mod_ring p)) /\
    (!i j c. i IN ixnums (abc_scale_big_n sc) /\ j < abc_scale_n sc /\
             c IN abc_cost_data_plus_set d
             ==> abc_cost_data_residue_fplus (res:(A)abc_cost_data_residue)
                   (abc_cost_data_label i) j c IN
                 rmatrix (integer_mod_ring p) (abc_cost_data_residue_v res)
                   (abc_cost_data_residue_b res))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_even_fibers]) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_red] THEN
      ASM_SMT_TAC[ABC_COST_TAIL_RESULT_RED_CARRIER; PRIME_IMP_NZ];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abc_scale_s sc /\ &1 <= abc_scale_s sc`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_SCALE_S_POS; ABC_SCALE_ONE_LE_S]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_cost_scene_g (abc_scale_scene sc) = abc_scale_s sc pow 20 /\
    abc_cost_scene_height (abc_scale_scene sc) = &1 / abc_scale_s sc pow 40`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_scale_scene; ABC_COST_SCENE_OF_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &(CARD (abc_cost_data_d (d:(A,num)abc_cost_data))) /\
    &0 < &(CARD (abc_cost_data_residue_b (res:(A)abc_cost_data_residue))) /\
    &0 < &(CARD (abc_cost_data_residue_v (res:(A)abc_cost_data_residue)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; CARD_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_UPPER_PRICE_MONO_PRIME THEN
  EXISTS_TAC `integer_mod_ring p` THEN
  EXISTS_TAC
   `((&2 * &(abc_scale_n sc) +
      (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
      (--(abc_scale_lam sc) * abc_scale_b sc)) +
     (log(&(CARD (abc_cost_data_dn sc (d:(A,num)abc_cost_data)))) +
      log(&(CARD (ixpow (abc_cost_data_residue_b
                           (res:(A)abc_cost_data_residue))
                        (abc_scale_n sc)))))) +
    abc_cost_scene_height (abc_scale_scene sc) *
    (&1001 * &(abc_scale_n sc) * abc_scale_b sc +
     (&(abc_scale_n sc) * abc_scale_b sc +
      &(abc_scale_n sc) * (abc_scale_cmask sc * abc_scale_b sc))) +
    log(&2) +
    (lib_rlog(&(CARD (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc)))) +
     abc_cost_scene_g (abc_scale_scene sc) *
     lib_rlog(&(CARD (ixpow (abc_cost_data_residue_v res) (abc_scale_n sc)))))`
  THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABC_COST_UPPER_PRICE_CHEAP_RECTANGLE THEN
    MAP_EVERY EXISTS_TAC [`integer_mod_ring p`; `w:real`; `n:num`] THEN
    ASM_SIMP_TAC[abc_cost_data_dn; GSYM abc_cost_tail_idx;
                 TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXPROD;
                 TR_BASIC_FINITE_IXNUMS; REAL_LE_DIV; REAL_POW_LE; REAL_POS;
                 REAL_LT_IMP_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
      EXISTS_TAC
       `exp(&2 * &(abc_scale_n sc) +
            (abc_scale_beta sc * &(abc_scale_n sc) / &2) *
            (--(abc_scale_lam sc) * abc_scale_b sc)) *
        &(CARD (abc_cost_data_d (d:(A,num)abc_cost_data) CROSS
                abc_cost_data_residue_b (res:(A)abc_cost_data_residue)))
        pow (abc_scale_n sc)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ABC_COST_RANK_HCUT_TAIL THEN
        MAP_EVERY EXISTS_TAC
         [`abc_cost_data_minus_set (d:(A,num)abc_cost_data)`;
          `abc_cost_data_plus_set (d:(A,num)abc_cost_data)`;
          `abc_scale_kappa sc`] THEN
        ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; TR_BASIC_FINITE_IXNUMS;
                     REAL_ARITH `--a * b <= &0 <=> &0 <= a * b`; REAL_LE_MUL;
                     REAL_LT_IMP_LE; ABC_SCALE_LAM_POS; ABC_SCALE_KAPPA_POS;
                     ABC_SCALE_B_POS] THEN
        REPEAT CONJ_TAC THENL
         [REAL_ARITH_TAC;
          ASM_SMT_TAC[TR_BASIC_CARD_IXNUMS; ABC_SCALE_LOG_BIG_N_LE;
            ABC_SCALE_BIG_N_POS; EXP_LOG; REAL_EXP_MONO_LE; REAL_EXP_ADD;
            ABC_COST_TAIL_RESULT_RATE_WITH_LABELS];
          MATCH_MP_TAC ABC_COST_TAIL_RESULT_SPLIT_RELABEL THEN
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_EXP_ADD; TR_BASIC_CARD_IXPOW; CARD_CROSS;
        GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; EXP_LOG; REAL_POW_LT;
        REAL_POW_MUL; REAL_LE_REFL];
      SUBGOAL_THEN
       `&(CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data))) <=
        exp(abc_scale_b sc) /\
        &(CARD (abc_cost_data_plus_set d)) <=
        exp(abc_scale_cmask sc * abc_scale_b sc) /\
        &(abc_scale_big_n sc) <=
        exp(&1001 * &(abc_scale_n sc) * abc_scale_b sc)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[CARD_EQ_0; ABC_SCALE_BIG_N_POS; EXP_LOG;
         REAL_EXP_MONO_LE; ABC_SCALE_LOG_BIG_N_LE];
        ALL_TAC] THEN
      MATCH_MP_TAC TR_MATRIX_APPROX_LOW_RANK_MONO THEN
      EXISTS_TAC
       `&(CARD (ixnums (abc_scale_big_n sc)) *
          CARD (abc_cost_data_minus_set (d:(A,num)abc_cost_data)) EXP
          abc_scale_n sc *
          CARD (abc_cost_data_plus_set d) EXP abc_scale_n sc)` THEN
      ASM_SMT_TAC[ABC_COST_RANK_VCUT_TAIL; FIELD_INTEGER_MOD_RING;
        TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; REAL_OF_NUM_MUL;
        REAL_OF_NUM_POW; REAL_EXP_ADD; REAL_LE_MUL2; REAL_EXP_N; REAL_POW_LE2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_cost_scene_g (abc_scale_scene sc) *
    log(&(CARD (ixpow (abc_cost_data_residue_v (res:(A)abc_cost_data_residue))
                      (abc_scale_n sc)))) <=
    abc_cost_scene_g (abc_scale_scene sc) *
    (&(abc_scale_n sc) * abc_scale_s sc pow 5 +
     log(&(CARD (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc)))))`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; ABC_COST_SCENE_GONE; TR_BASIC_CARD_IXPOW;
      REAL_OF_NUM_POW; LOG_POW; REAL_ADD_LDISTRIB];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_COST_TAIL_RESULT_NET; ABC_COST_SCENE_DIST_LM;
    ABC_COST_SCENE_DIST_AT; LIB_RLOG_POS; TR_BASIC_CARD_IXPOW; REAL_OF_NUM_POW;
    REAL_POW_LT]);;
