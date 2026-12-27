(* ========================================================================= *)
(* Specializations of the comparison for local transformations               *)
(* (RH/rh_pressure_sector_comparison.ml): the same-label kernel comparison   *)
(* (RH_GRADED_PRESSURE_KERNEL, from RH_GRADED_TRANSFORM_PRESSURE), and       *)
(* repetition (RH_GRADED_REPEAT_RATE, from RH_GRADED_TRANSFORM_PICK: the     *)
(* identity kernel has only one source total, so sectors and rates pass to   *)
(* multiples of the length and total).                                       *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_comparison.ml,                            *)
(* RH/rh_pressure_sector_basic.ml, Tensor/rh_price_view_pure.ml).            *)
(*  - A plane price is the predicate rh_plane_price k v P on the value       *)
(*    function P (field k:A ring, absolute value v).                         *)
(*  - RH_GRADED_PRESSURE_KERNEL is the kernel law of rh_graded_laws          *)
(*    (RH/rh_pressure_sector_law.ml) with rh_plane_price k v P: Rs is a set  *)
(*    of elements of k of absolute value at most 1, the kernel U takes       *)
(*    values in k and is pure over subring_generated k Rs; the sum over the  *)
(*    degrees of a is ring_sum over the degree set (with a hypothesis of     *)
(*    finite support).                                                       *)
(*  - RH_GRADED_REPEAT_RATE: a nonzero sector is rh_graded_sector_nonzero k  *)
(*    a n e, m times e is rh_graded_deg_nsmul m e                            *)
(*    (RH/rh_pressure_sector_count.ml), and e is a degree of a (e IN         *)
(*    rh_graded_degrees a).                                                  *)
(*  - Internal: RH_GRADED_KERNEL_... (the transform of a kernel, built in    *)
(*    the proof of RH_GRADED_PRESSURE_KERNEL, and the identity transform,    *)
(*    RH_GRADED_KERNEL_ID_TRANSFORM; projections of product views and        *)
(*    codes).                                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_defs.ml";;
needs "RH/rh_pressure_sector_comparison.ml";;
needs "RH/rh_pressure_sector_basic.ml";;
needs "Tensor/rh_price_view_pure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_KERNEL_COMAP_I = prove
 (`!V:(real^2)view. rh_view_comap (rh_view_carrier V) V I = V`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_COMAP; I_THM; RH_VIEW_REL_IN]);;

let RH_GRADED_KERNEL_PURE_DROP = prove
 (`!(k:A ring) (V:(real^2)view) W1 W2 Q (TT:idx->A).
        rh_view_pure k (rh_view_prod V (rh_view_prod W1 W2)) TT
        ==> rh_view_pure k (rh_view_prod V (rh_view_prod W1 (rh_view_prod W2 Q)))
              (\z. TT (ixpair (ixfst z) (ixpair (ixfst (ixsnd z))
                                           (ixfst (ixsnd (ixsnd z))))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
    [`k:A ring`; `rh_view_prod (V:(real^2)view) (rh_view_prod W1 W2)`;
     `rh_view_prod (V:(real^2)view) (rh_view_prod W1 (rh_view_prod W2 Q))`;
     `TT:idx->A`;
     `\z:idx. ixpair (ixfst z) (ixpair (ixfst (ixsnd z)) (ixfst (ixsnd (ixsnd z))))`]
    RH_VIEW_PURE_PULL)) THEN
  ASM_SMT_TAC[RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD_PAIR;
    RH_VIEW_REL_PROD]);;

let RH_GRADED_PRESSURE_KERNEL = prove
 (`!(k:A ring) v P a b Rs U eta_r.
       rh_plane_price k v P /\
       rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
       (!x. x IN Rs ==> x IN ring_carrier k /\ v x <= &1) /\
       rh_view_le (rh_view_center (rh_graded_label b))
                  (rh_view_center (rh_graded_label a)) /\
       rh_view_pure (subring_generated k Rs)
         (rh_view_prod (rh_view_center (rh_graded_label a))
            (rh_view_prod (rh_graded_degree_view a) (rh_graded_degree_view b)))
         (\z. U (ixfst z) (rh_graded_decode a (ixfst (ixsnd z)))
                (rh_graded_decode b (ixsnd (ixsnd z)))) /\
       (!l e. l IN rh_graded_l a /\ e IN rh_graded_degrees b
              ==> FINITE {d | d IN rh_graded_degrees a /\
                              ~(ring_mul k (rh_graded_coeff a l d) (U l d e) =
                                ring_0 k)}) /\
       (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
              ==> rh_graded_coeff b l e =
                  ring_sum k (rh_graded_degrees a)
                    (\d. ring_mul k (rh_graded_coeff a l d) (U l d e))) /\
       (!l d e. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
                e IN rh_graded_degrees b /\
                ~(ring_mul k (rh_graded_coeff a l d) (U l d e) = ring_0 k)
                ==> rh_graded_score b e <= rh_graded_score a d + eta_r)
       ==> lib_ereal_le (rh_graded_pressure k b P)
             (lib_ereal_add (rh_graded_pressure k a P) (lib_ereal eta_r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_GRADED_TRANSFORM_PRESSURE THEN
  MAP_EVERY EXISTS_TAC
   [`v:A->real`;
    `RhGradedTransform (Rs:A->bool) I
       (rh_view_center (rh_graded_label (a:(A)rh_graded))) (vec 0)
       {ixunit} (\l:idx. ixunit)
       (\l d e (j:idx). (U:idx->(idx->num)#(idx->num)->(idx->num)#(idx->num)->A)
                          l d e)`] THEN
  ASM_REWRITE_TAC[rh_graded_transform; rh_graded_transform_rs; rh_graded_transform_f;
    rh_graded_transform_b; rh_graded_transform_s; rh_graded_transform_q; rh_graded_transform_g;
    rh_graded_transform_u; I_THM; IN_SING; RH_VIEW_REL_CENTER; GSYM rh_graded_l] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_KERNEL_COMAP_I; RH_VIEW_REL_CENTER; rh_graded_l; RH_VIEW_LE_REFL];
    ASM_SMT_TAC[RH_VIEW_LE_TRANS; RH_VIEW_LE_SUP];
    FIRST_X_ASSUM(MP_TAC o SPEC `rh_view_atom (vec 0:real^2) {ixunit}` o
      MATCH_MP RH_GRADED_KERNEL_PURE_DROP) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{l | l IN rh_graded_l (a:(A)rh_graded) /\ l = l'} = {l'}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SING; RING_SUM];
    ASM_SMT_TAC[]]);;

let RH_GRADED_KERNEL_REL_PROD3 = prove
 (`!(V:(real^2)view) W1 W2 Q s x y.
        rh_view_rel (rh_view_prod V (rh_view_prod W1 (rh_view_prod W2 Q))) s x y
        ==> rh_view_rel W1 s (ixfst (ixsnd x)) (ixfst (ixsnd y)) /\
            rh_view_rel W2 s (ixfst (ixsnd (ixsnd x))) (ixfst (ixsnd (ixsnd y)))`,
  REPEAT GEN_TAC THEN SIMP_TAC[RH_VIEW_REL_PROD]);;

let RH_GRADED_KERNEL_IXPROD_PROJ = prove
 (`!X Y a. a IN ixprod X Y ==> ixfst a IN X /\ ixsnd a IN Y`,
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_GRADED_KERNEL_IN_PROD3 = prove
 (`!(V:(real^2)view) W1 W2 Q z.
        z IN rh_view_carrier (rh_view_prod V (rh_view_prod W1 (rh_view_prod W2 Q)))
        ==> ixfst (ixsnd z) IN rh_view_carrier W1 /\
            ixfst (ixsnd (ixsnd z)) IN rh_view_carrier W2`,
  ASM_SMT_TAC[RH_VIEW_REL_PROD; RH_GRADED_KERNEL_IXPROD_PROJ]);;

let RH_GRADED_KERNEL_DECODE_INJ = prove
 (`!(a:(A)rh_graded) c c'.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        c IN rh_view_carrier (rh_graded_degree_view a) /\
        c' IN rh_view_carrier (rh_graded_degree_view a)
        ==> (rh_graded_decode a c = rh_graded_decode a c' <=> c = c')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  UNDISCH_TAC `c IN rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded))` THEN
  UNDISCH_TAC `c' IN rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded))` THEN
  ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; IN_IMAGE] THEN
  ASM_SMT_TAC[RH_GRADED_TRANSFORM_DECODE_CODE]);;

let RH_GRADED_KERNEL_ID_TRANSFORM = prove
 (`!(k:A ring) v P a.
        rh_plane_price k v P /\ rh_graded k a
        ==> rh_graded_transform k v a a (&0)
              (RhGradedTransform {} I (rh_view_center (rh_graded_label a)) (vec 0)
                 {ixunit} (\l:idx. ixunit)
                 (\l d e (j:idx). if d = e then ring_1 k else ring_0 k))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_graded_transform; rh_graded_transform_rs; rh_graded_transform_f;
    rh_graded_transform_b; rh_graded_transform_s; rh_graded_transform_q; rh_graded_transform_g;
    rh_graded_transform_u; I_THM; IN_SING; NOT_IN_EMPTY; RH_VIEW_REL_CENTER; GSYM rh_graded_l;
    RH_VIEW_LE_SUP] THEN
  SUBGOAL_THEN `FINITE (rh_graded_x (a:(A)rh_graded)) /\ FINITE (rh_graded_i a) /\
                (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
                       ==> rh_graded_coeff a l d IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_graded; GSYM rh_graded_degrees]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_KERNEL_COMAP_I; RH_VIEW_REL_CENTER; rh_graded_l; RH_VIEW_LE_REFL];
    MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
    EXISTS_TAC `\z:idx. if ixfst (ixsnd z) = ixfst (ixsnd (ixsnd z))
                        then ring_1 (subring_generated (k:A ring) {})
                        else ring_0 (subring_generated k {})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL
       [`subring_generated (k:A ring) {}`;
        `rh_view_prod (rh_view_center (rh_graded_label (a:(A)rh_graded)))
           (rh_view_prod (rh_graded_degree_view a)
              (rh_view_prod (rh_graded_degree_view a)
                 (rh_view_atom (vec 0:real^2) {ixunit})))`;
        `rh_graded_degree_view (a:(A)rh_graded)`;
        `\z:idx. ixfst (ixsnd z)`; `\z:idx. ixfst (ixsnd (ixsnd z))`]
       RH_VIEW_PURE_EQ)) THEN
      ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_SEPARATES; RH_VIEW_LE_DEF; RH_VIEW_REL_COMAP;
        RH_VIEW_REL_IN; RH_GRADED_KERNEL_REL_PROD3];
      ASM_SMT_TAC[SUBRING_GENERATED; RH_GRADED_KERNEL_IN_PROD3; RH_GRADED_KERNEL_DECODE_INJ]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{e:(idx->num)#(idx->num)}` THEN ASM_SMT_TAC[FINITE_SING; RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{l | l IN rh_graded_l (a:(A)rh_graded) /\ l = l'} = {l'}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_SING; RING_SUM] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (rh_graded_degrees (a:(A)rh_graded))
        (\d. if d = e then rh_graded_coeff a l' e else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]];
    ASM_SMT_TAC[RING_MUL_RZERO]]);;

let RH_GRADED_REPEAT_RATE = prove
 (`!(k:A ring) v P a m n e.
        rh_plane_price k v P /\ rh_graded k a /\
        0 < m /\ 0 < n /\ e IN rh_graded_degrees a /\
        rh_graded_sector_nonzero k a n e
        ==> rh_graded_sector_nonzero k a (m * n) (rh_graded_deg_nsmul m e) /\
            rh_graded_rate k a P n e <=
            rh_graded_rate k a P (m * n) (rh_graded_deg_nsmul m e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:plane_price`; `a:(A)rh_graded`;
                 `a:(A)rh_graded`; `&0`;
                 `RhGradedTransform {} I (rh_view_center (rh_graded_label (a:(A)rh_graded)))
                    (vec 0) {ixunit} (\l:idx. ixunit)
                    (\l d e (j:idx). if d = e then ring_1 (k:A ring) else ring_0 k)`]
         RH_GRADED_TRANSFORM_PICK) THEN
  ASM_SIMP_TAC[RH_GRADED_KERNEL_ID_TRANSFORM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real` (MP_TAC o SPECL
    [`m:num`; `n:num`; `e:(idx->num)#(idx->num)`;
     `{rh_graded_deg_nsmul m (e:(idx->num)#(idx->num))}`])) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; SING_SUBSET; IN_SING; CARD_SING;
                  LOG_1; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `e IN rh_graded_degrees (a:(A)rh_graded)` THEN
      ASM_SIMP_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM; rh_graded_deg_nsmul; MULT_EQ_0];
      ALL_TAC];
    MESON_TAC[]] THEN
  X_GEN_TAC `d:(idx->num)#(idx->num)` THEN
  REWRITE_TAC[rh_graded_transform_live; rh_graded_transform_term;
              rh_graded_transform_u] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:idx` (X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `x IN rh_graded_indices (rh_graded_l (a:(A)rh_graded))
                 (rh_graded_x a) (rh_graded_i a) (m * n) d` THEN
  REWRITE_TAC[rh_graded_indices; rh_graded_word_codes] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RH_GRADED_KERNEL_IXPROD_PROJ th)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `ww:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!i. i < m * n
                    ==> (ww:num->(idx->num)#(idx->num)) i =
                        rh_graded_transform_deg (a:(A)rh_graded) m n z i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[rh_graded_word_code;
      TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`rh_graded_x (a:(A)rh_graded)`; `rh_graded_i (a:(A)rh_graded)`;
                   `(m:num) * n`; `d:(idx->num)#(idx->num)`;
                   `ww:num->(idx->num)#(idx->num)`] RH_GRADED_WORD_CODE) THEN
    ASM_REWRITE_TAC[GSYM rh_graded_degrees] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[rh_graded_decode; RH_GRADED_DEG_CODE; GSYM rh_graded_degrees] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_graded]) THEN
    ASM_REWRITE_TAC[GSYM rh_graded_degrees; rh_graded_l] THEN
    UNDISCH_TAC `ixfst x IN ixpow (rh_graded_l (a:(A)rh_graded)) (m * n)` THEN
    REWRITE_TAC[ixpow; rh_graded_l] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  UNDISCH_TAC `ww IN rh_graded_word rh_graded_deg_add (m * n)
                  (d:(idx->num)#(idx->num))` THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS
   `iterate rh_graded_deg_add {i | i < m * n}
      (rh_graded_transform_deg (a:(A)rh_graded) m n z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ (CONJUNCT1(CONJUNCT2 RH_GRADED_DEG_ADD_MONOIDAL))) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_GRADED_TRANSFORM_SUM_DEG; rh_graded_deg_nsmul]);;
