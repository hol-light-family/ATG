(* ========================================================================= *)
(* The two row-shift bounds. A shift by arbitrary signals, when the weight   *)
(* depends only on the unshifted rows (the weight is unchanged):             *)
(* RH_BOSE_SHIFT_LE_INDEPENDENT; a shift by signals with zero constant       *)
(* term, with an arbitrary weight (shifted as well, by formal-series         *)
(* substitution): RH_BOSE_SHIFT_LE.                                          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_shift_cost.ml,                              *)
(* RH/rh_pressure_bose_shift_basic.ml, RH/rh_pressure_bose_yoneda.ml).       *)
(*  - RH_BOSE_SHIFT_LE is the seventh conjunct of rh_bose_law_at             *)
(*    (RH/rh_pressure_bose_law.ml), with the hypotheses rh_pricing r k pr    *)
(*    and &0 < t.                                                            *)
(*  - The system is a valid system TT with rh_bose_x TT = ixsum Xs Ys (the   *)
(*    labels, Xs and Ys are FINITE sets); the shift signals z have z y in    *)
(*    rh_signal_ring r (rh_bose_l TT) Xs for y IN Ys.                        *)
(*  - In RH_BOSE_SHIFT_LE_INDEPENDENT the weight w lies in                   *)
(*    rh_bose_weight_ring k (rh_bose_l TT) Xs, and its renaming into the     *)
(*    rows of TT is rh_bose_weight_rename k (rh_bose_l TT) ixinl w.          *)
(*  - Internal: RH_BOSE_SUBSTITUTE_SLICE (by induction on polynomials over   *)
(*    the field, through the code bijection ixcase INL INR); its use with    *)
(*    RH_SLICES_HAS_SHIFT_OF_POLY is RH_BOSE_SUBSTITUTE_HAS_SHIFT. The shift *)
(*    family is first made zero off the new rows                             *)
(*    (RH_BOSE_SUBSTITUTE_SHIFT_CONG: the shift of a signal in the rows only *)
(*    depends on z over Ys), so that every shift series lies in the power    *)
(*    series ring.                                                           *)
(*  - Internal for RH_BOSE_SHIFT_LE: RH_BOSE_SUBSTITUTE_HAS_SHIFT_LOCAL, the *)
(*    shift predicate rh_slices_has_shift for a ring homomorphism (on the    *)
(*    series in the finitely many variables INL Xs, INR Ys, continuous       *)
(*    there, fixing the INL series over Xs), proved from                     *)
(*    RH_BOSE_SUBSTITUTE_SHIFT_POLY_LOCAL (induction on polynomials over the *)
(*    series ring in Xs). The homomorphism is the substitution of the shift  *)
(*    variables (finitely many variables, RH_BOSE_MV_SUBST_HOM) between      *)
(*    renamings by the code ixcase INL INR and its inverse d:                *)
(*    RH_BOSE_SUBSTITUTE_F_HOM, _F_CONT, _F_INL, _F_INR, _F_RENAME_C;        *)
(*    RH_BOSE_SUBSTITUTE_HAS_SHIFT_GEN is the hypothesis rh_slices_has_shift *)
(*    of RH_BOSE_SHIFT_COST. Helpers: RH_BOSE_SUBSTITUTE_POWSER_SUPPORT,     *)
(*    _INDEX_VARS, _SLICE_LOCAL, _EMBED_LOCAL, _POWSER_SUBRING_EQ,           *)
(*    _SMALL_OPS, _SUM_SMALL, _MONO_SMALL, _PUSH_CONG, _RENAME_CONG, _CODE,  *)
(*    _PUSH_CODE, _RENAME_D_APPLY, _RENAME_C_APPLY, _CODOMAIN,               *)
(*    _SHIFT_VAR_FACTS, _CODES, _SHIFT_VAR_AT, _SUBST_CONG,                  *)
(*    _WEIGHT_SHIFT_IN.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_shift_cost.ml";;
needs "RH/rh_pressure_bose_shift_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_SUBSTITUTE_SLICE = prove
 (`!(k:B ring) Ls Xs Ys (zk:idx->idx->(idx->num)->B) l.
        l IN Ls /\ (!y. zk y IN ring_carrier (rh_signal_ring k Ls Xs))
        ==> !P. P IN ring_carrier (poly_ring k (ixsum Xs Ys))
                ==> ?Q. Q IN ring_carrier
                          (poly_ring (powser_ring k (:idx)) (:idx)) /\
                        rh_slices_embed Q =
                        rh_mv_rename k (ixcase INL INR:idx->idx+idx) P /\
                        rh_slices_embed
                          (tr_mv_polynomial_translate (powser_ring k (:idx))
                             (\y. zk y l) Q) =
                        rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                          (poly_extend (k,poly_ring k (:idx)) (poly_const k)
                             (\i. rh_signal_shift_var k Ls zk i l) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. (zk:idx->idx->(idx->num)->B) y l IN ring_carrier (poly_ring k Xs) /\
        zk y l IN ring_carrier (powser_ring k (:idx))`
  (LABEL_TAC "zk") THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:idx`) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[POLY_IN_POWSER_RING; POLY_RING_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ixsum Xs Ys
        ==> rh_signal_shift_var (k:B ring) Ls zk i l IN
            ring_carrier (poly_ring k (:idx))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; RH_BOSE_SB_SHIFT_VAR_POLY];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:idx`,`:X`; `:idx`,`:Y`] (ISPEC `k:B ring` RH_SLICES_EMBED)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:B ring) (:idx)`; `(:idx)`;
                 `\y. (zk:idx->idx->(idx->num)->B) y l`]
    TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `poly_ring (k:B ring) (:idx)`; `ixsum (Xs:idx->bool) Ys`;
                 `poly_const (k:B ring):B->(idx->num)->B`;
                 `\i. rh_signal_shift_var (k:B ring) Ls zk i l`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `ixsum (Xs:idx->bool) Ys`; `(:idx+idx)`;
                 `ixcase INL INR:idx->idx+idx`] RH_MV_RENAME_POLY_HOM) THEN
  REWRITE_TAC[IN_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(:idx)`; `(:idx+idx)`;
                 `ixcase INL INR:idx->idx+idx`] RH_MV_RENAME_POLY_HOM) THEN
  REWRITE_TAC[IN_UNIV] THEN DISCH_TAC THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    EXISTS_TAC `poly_const (powser_ring k (:idx)) (poly_const (k:B ring) c:(idx->num)->B)
                :(idx->num)->(idx->num)->B` THEN
    ASM_SIMP_TAC[POLY_CONST; POWSER_CONST; RH_SLICES_EMBED_C;
                 TR_MV_POLYNOMIAL_TRANSLATE_C; RH_MV_RENAME_CONST;
                 POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `poly_const (powser_ring k (:idx)) (poly_var (k:B ring) x:(idx->num)->B)
                    :(idx->num)->(idx->num)->B` THEN
      ASM_SIMP_TAC[POLY_CONST; POWSER_VAR; IN_UNIV; RH_SLICES_EMBED_C; TR_MV_POLYNOMIAL_TRANSLATE_C;
        RH_MV_RENAME_VAR; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
        TR_BASIC_IXINL_IN_IXSUM] THEN
      ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_VAR_APPLY;
                   RH_MV_RENAME_VAR];
      EXISTS_TAC `poly_var (powser_ring k (:idx)) (y:idx)
                    :(idx->num)->(idx->num)->B` THEN
      ASM_SIMP_TAC[POLY_VAR; IN_UNIV; RH_SLICES_EMBED_X; TR_MV_POLYNOMIAL_TRANSLATE_X;
        RH_MV_RENAME_VAR; TR_BASIC_IXCASE; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
        TR_BASIC_IXINL_IN_IXSUM] THEN
      (REWRITE_TAC[GSYM(ISPECL [`powser_ring (k:B ring) (:idx)`; `(:idx)`]
                    (el 4 (CONJUNCTS POLY_RING_CLAUSES)))]) THEN
      (MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
   `ring_homomorphism (poly_ring (powser_ring (k:B ring) (:idx)) (:idx),
                       powser_ring k (:idx+idx))
      (rh_slices_embed:((idx->num)->(idx->num)->B)->((idx+idx)->num)->B)`)) THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RH_SLICES_EMBED_C; RH_SLICES_EMBED_X]) THEN
      (ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; RH_SIGNAL_RING; RESTRICTION;
         RH_SIGNAL_VAR_APPLY; RH_SIGNAL_RENAME_APPLY]) THEN
      (SUBGOAL_THEN `ring_polynomial (k:B ring) ((zk:idx->idx->(idx->num)->B) y l)`
    ASSUME_TAC THENL
   [REMOVE_THEN "zk" (MP_TAC o CONJUNCT1 o SPEC `y:idx`) THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC]) THEN
      (W(MP_TAC o PART_MATCH (lhand o rand) RH_MV_RENAME_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_MV_RENAME_IN; REWRITE_RULE[ring_powerseries] RING_POWERSERIES_VAR;
      RH_MV_RENAME_FF_POLY; ETA_AX; RING_POLYNOMIAL_VAR; RH_MV_RENAME_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC]) THEN
      (REWRITE_TAC[RH_MV_RENAME_VAR; TR_BASIC_IXCASE]) THEN
      (ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POLY; ETA_AX] THEN
  SUBGOAL_THEN `(ixcase INL INR:idx->idx+idx) o ixinl = INL` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]; ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC POLY_ADD_SYM THEN
  REWRITE_TAC[RH_MV_RENAME_POWERSERIES; RING_POWERSERIES_VAR])];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_ADD;
      RING_ADD; POLY_RING_CLAUSES; POWSER_RING_CLAUSES];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL; RING_MUL; POLY_RING_CLAUSES;
      POWSER_RING_CLAUSES]]);;

let RH_BOSE_SUBSTITUTE_HAS_SHIFT = prove
 (`!(r:A ring) (k:B ring) pr Ls Xs Ys z w l p.
        rh_pricing r k pr /\ FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs) /\
        p IN ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))
        ==> rh_slices_has_shift k (\y. rh_bose_series pr l (z y))
              (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                 (poly_mul k (rh_bose_weight_rename k Ls ixinl w l)
                    (rh_bose_series pr l p)))
              (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                 (poly_mul k (rh_bose_weight_rename k Ls ixinl w l)
                    (rh_bose_series pr l (rh_signal_shift r Ls z p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ABBREV_TAC `zk = \y. rh_signal_map (Ls:idx->bool)
                     (rh_pricing_map (pr:pricing))
                     ((z:idx->idx->(idx->num)->A) y)` THEN
  SUBGOAL_THEN `!y. (zk:idx->idx->(idx->num)->B) y IN
                    ring_carrier (rh_signal_ring k (Ls:idx->bool) (Xs:idx->bool))`
  (LABEL_TAC "zk") THENL
   [EXPAND_TAC "zk" THEN GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y)) =
                (\y. (zk:idx->idx->(idx->num)->B) y l)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SERIES_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_map (Ls:idx->bool) (rh_pricing_map pr) (p:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring (k:B ring) Ls (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) Ys)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_series pr l (p:idx->(idx->num)->A) IN
    ring_carrier (poly_ring (k:B ring) (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_SERIES_DEF] THEN
    UNDISCH_TAC `rh_signal_map (Ls:idx->bool) (rh_pricing_map pr) (p:idx->(idx->num)->A) IN
                 ring_carrier (rh_signal_ring (k:B ring) Ls (ixsum (Xs:idx->bool) Ys))` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_series pr l (rh_signal_shift (r:A ring) Ls z p) =
    poly_extend ((k:B ring),poly_ring k (:idx)) (poly_const k)
      (\i. rh_signal_shift_var k Ls zk i l) (rh_bose_series pr l p)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_SERIES_DEF] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                   `z:idx->idx->(idx->num)->A`; `rh_pricing_map (pr:pricing)`;
                   `p:idx->(idx->num)->A`] RH_SIGNAL_MAP_SHIFT) THEN
    ASM_SMT_TAC[RH_SIGNAL_SHIFT_APPLY];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_bose_series (pr:pricing) l (p:idx->(idx->num)->A)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(idx->num)->(idx->num)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq1") (LABEL_TAC "eq2")))) THEN
  ASM_SIMP_TAC[rh_bose_weight_rename; RESTRICTION] THEN
  SUBGOAL_THEN `((w:idx->(idx->num)->B) l) IN ring_carrier (powser_ring (k:B ring) (Xs:idx->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weight_ring k Ls Xs)` THEN
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries (k:B ring) ((w:idx->(idx->num)->B) l) /\ poly_vars k ((w:idx->(idx->num)->B) l) SUBSET (Xs:idx->bool) /\
    ((w:idx->(idx->num)->B) l) IN ring_carrier (powser_ring (k:B ring) (:idx))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `((w:idx->(idx->num)->B) l) IN ring_carrier (powser_ring (k:B ring) (Xs:idx->bool))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ring_polynomial (k:B ring) q
        ==> (rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx)) (poly_mul k (rh_mv_rename k ixinl ((w:idx->(idx->num)->B) l)) q) =
            poly_mul k (rh_mv_rename k INL ((w:idx->(idx->num)->B) l)) ((rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx)) q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_MV_RENAME_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_MV_RENAME_POWERSERIES; RING_POLYNOMIAL_IMP_POWERSERIES] THEN
      CONJ_TAC THEN GEN_TAC THENL
       [MATCH_MP_TAC RH_MV_RENAME_FF_POWSER THEN
        EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
        ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_MV_RENAME_POWERSERIES; ETA_AX] THEN
        ASM_SMT_TAC[RH_MV_RENAME_POLY_VARS; IN_IMAGE; TR_BASIC_IN_IXSUM];
        MATCH_MP_TAC RH_MV_RENAME_FF_POLY THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POWSER; ETA_AX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. (zk:idx->idx->(idx->num)->B) y l IN ring_carrier (powser_ring (k:B ring) (:idx))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REMOVE_THEN "zk" (MP_TAC o SPEC `y:idx`) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC POLY_IN_POWSER_RING THEN
    MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `Xs:idx->bool` THEN
    ASM_SIMP_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (k:B ring) (rh_bose_series
   (pr:pricing) l
   (p:idx->(idx->num)->A)) /\ ring_polynomial k ((poly_extend ((k:B ring),poly_ring k (:idx)) (poly_const k)
   (\i. rh_signal_shift_var k (Ls:idx->bool) (zk:idx->idx->(idx->num)->B) i l)) (rh_bose_series
   (pr:pricing) l
   (p:idx->(idx->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(rh_bose_series
   (pr:pricing) l
   (p:idx->(idx->num)->A)) IN ring_carrier (poly_ring (k:B ring) (ixsum (Xs:idx->bool) Ys))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM];
      MP_TAC(ISPECL [`k:B ring`; `poly_ring (k:B ring) (:idx)`; `ixsum (Xs:idx->bool) Ys`;
                     `poly_const (k:B ring):B->(idx->num)->B`;
                     `\i. rh_signal_shift_var (k:B ring) Ls zk i l`]
        RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
        ASM_SIMP_TAC[SUBSET_UNIV; RH_BOSE_SB_SHIFT_VAR_POLY];
        DISCH_THEN(MP_TAC o SPEC `(rh_bose_series (pr:pricing) l (p:idx->(idx->num)->A))` o
          MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER))] THEN
      ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "eq1" (SUBST1_TAC o SYM) THEN REMOVE_THEN "eq2" (SUBST1_TAC o SYM) THEN
  MP_TAC(INST_TYPE [`:idx`,`:X`; `:idx`,`:Y`] (ISPEC `k:B ring` RH_SLICES_EMBED)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`(powser_ring (k:B ring) (:idx))`; `(:idx)`; `\y. (zk:idx->idx->(idx->num)->B) y l`]
    TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring) (rh_mv_rename k INL ((w:idx->(idx->num)->B) l)) ((rh_slices_embed:((idx->num)->(idx->num)->B)->((idx+idx)->num)->B) Q) =
    (rh_slices_embed:((idx->num)->(idx->num)->B)->((idx+idx)->num)->B) (ring_mul (poly_ring (powser_ring (k:B ring) (:idx)) (:idx)) (poly_const (powser_ring (k:B ring) (:idx)) ((w:idx->(idx->num)->B) l)
   :(idx->num)->(idx->num)->B) Q) /\
    poly_mul (k:B ring) (rh_mv_rename k INL ((w:idx->(idx->num)->B) l)) ((rh_slices_embed:((idx->num)->(idx->num)->B)->((idx+idx)->num)->B) ((tr_mv_polynomial_translate (powser_ring (k:B ring) (:idx))
   (\y. (zk:idx->idx->(idx->num)->B) y l)) Q)) =
    (rh_slices_embed:((idx->num)->(idx->num)->B)->((idx+idx)->num)->B) ((tr_mv_polynomial_translate (powser_ring (k:B ring) (:idx))
   (\y. (zk:idx->idx->(idx->num)->B) y l)) (ring_mul (poly_ring (powser_ring (k:B ring) (:idx)) (:idx)) (poly_const (powser_ring (k:B ring) (:idx)) ((w:idx->(idx->num)->B) l)
   :(idx->num)->(idx->num)->B) Q))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER; TR_MV_POLYNOMIAL_TRANSLATE_C;
     RH_SLICES_EMBED_C; POWSER_RING_CLAUSES; POLY_CONST];
    MATCH_MP_TAC RH_SLICES_HAS_SHIFT_OF_POLY THEN ASM_SIMP_TAC[RING_MUL; POLY_CONST]]);;

let RH_BOSE_SUBSTITUTE_SHIFT_CONG = prove
 (`!(r:A ring) Ls Xs Ys z z' p.
        (!y. y IN Ys ==> z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y. y IN Ys ==> z' y = z y) /\
        p IN ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))
        ==> rh_signal_shift r Ls z' p = rh_signal_shift r Ls z p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_signal_shift; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; RH_BOSE_SB_SHIFT_VAR_POLY];
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE];
    UNDISCH_TAC `(p:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) Ys))` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM]]);;

let RH_BOSE_SHIFT_LE_INDEPENDENT = prove
 (`!(r:A ring) (k:B ring) pr t TT Xs Ys z w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
        FINITE (rh_bose_l TT) /\ FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys
             ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
        (!y. y IN Ys
             ==> rh_bose_taps r TT
                   (rh_signal_rename r (rh_bose_l TT) ixinl (z y))
                   (rh_bose_row TT (ixinr y))) /\
        w IN ring_carrier (rh_bose_weight_ring k (rh_bose_l TT) Xs)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_shift r TT z) pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
              (rh_bose_press k TT pr t
                 (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z0 = \y. if y IN Ys then (z:idx->idx->(idx->num)->A) y
                       else ring_0 (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool))` THEN
  SUBGOAL_THEN `!y. y IN Ys ==> (z0:idx->idx->(idx->num)->A) y = z y` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_shift (r:A ring) TT z = rh_bose_shift r TT z0` SUBST1_TAC THENL
   [REWRITE_TAC[rh_bose_shift] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_SHIFT_CONG THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
    ASM_SIMP_TAC[RING_0] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:idx` th) THEN
      ASM_SIMP_TAC[rh_bose_signals] THEN NO_TAC) ORELSE
    ASM_MESON_TAC[rh_bose_signals; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_SHIFT_COST THEN
  MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `rh_bose_weight_rename (k:B ring) (rh_bose_l (TT:(A)rh_bose)) ixinl w IN
    ring_carrier (rh_bose_weights k TT)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[rh_bose_weights] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_bose_weight_ring (k:B ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool)` THEN
    ASM_SMT_TAC[RH_BOSE_WEIGHT_RENAME; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_HAS_SHIFT; rh_bose_signals; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The positive-order shift: the shift predicate for a continuous ring       *)
(* homomorphism, in local form.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_SUBSTITUTE_POWSER_SUPPORT = prove
 (`!(k:K ring) (V:X->bool) F m.
        F IN ring_carrier (powser_ring k V) /\ ~(F m = ring_0 k)
        ==> monomial_vars m SUBSET V`,
  ASM_SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC]);;

let RH_BOSE_SUBSTITUTE_INDEX_VARS = prove
 (`!(s:X->num) (e:Y->num).
        monomial_vars (rh_series_blocks_sum_index (s,e)) =
        IMAGE INL (monomial_vars s) UNION IMAGE INR (monomial_vars e)`,
  REWRITE_TAC[EXTENSION; monomial_vars; IN_ELIM_THM; IN_UNION; IN_IMAGE; FORALL_SUM_THM;
    RH_SERIES_BLOCKS_SUM_INDEX_INL; RH_SERIES_BLOCKS_SUM_INDEX_INR; sum_INJECTIVE;
    sum_DISTINCT] THEN
  MESON_TAC[]);;

let RH_BOSE_SUBSTITUTE_SLICE_LOCAL = prove
 (`!(k:K ring) (X0:X->bool) (Y0:Y->bool) FF.
        FF IN ring_carrier (powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0))
        ==> (!e. rh_slices_slice FF e IN ring_carrier (powser_ring k X0)) /\
            (!e. ~(monomial_vars e SUBSET Y0)
                 ==> rh_slices_slice FF e = ring_0 (powser_ring k (:X)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM] th)) THEN
  SUBGOAL_THEN
   `!s e. ~((FF:((X+Y)->num)->K) (rh_series_blocks_sum_index (s,e)) = ring_0 k)
          ==> monomial_vars (s:X->num) SUBSET X0 /\
              monomial_vars (e:Y->num) SUBSET Y0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `IMAGE INL (X0:X->bool) UNION IMAGE INR (Y0:Y->bool)`;
                   `FF:((X+Y)->num)->K`;
                   `rh_series_blocks_sum_index (s:X->num,e:Y->num)`]
                  RH_BOSE_SUBSTITUTE_POWSER_SUPPORT) THEN
    ASM_REWRITE_TAC[RH_BOSE_SUBSTITUTE_INDEX_VARS; SUBSET; IN_UNION; IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `e:Y->num` THENL
   [REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_powerseries; rh_slices_slice; rh_series_blocks_sum_equiv_right; INFINITE;
       RH_SERIES_BLOCKS_FINITE_VARS];
      ASM_SIMP_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC; rh_slices_slice;
        rh_series_blocks_sum_equiv_right]];
    DISCH_TAC THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; FUN_EQ_THM; COND_ID; rh_slices_slice;
      rh_series_blocks_sum_equiv_right] THEN
    ASM_MESON_TAC[]]);;

let RH_BOSE_SUBSTITUTE_EMBED_LOCAL = prove
 (`!(k:K ring) (X0:X->bool) (Y0:Y->bool) P.
        P IN ring_carrier (poly_ring (powser_ring k X0) Y0)
        ==> P IN ring_carrier (poly_ring (powser_ring k (:X)) (:Y)) /\
            rh_slices_embed P IN
            ring_carrier (powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `P IN ring_carrier (poly_ring (powser_ring (k:K ring) (:X)) (:Y))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `P IN ring_carrier (poly_ring (powser_ring (k:K ring) (X0:X->bool))
                                       (Y0:Y->bool))` THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial; ring_powerseries; SUBSET_UNIV;
      POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_slices_embed (P:(Y->num)->(X->num)->K) IN ring_carrier (powser_ring k (:X+Y))`
  MP_TAC THENL
   [MP_TAC(SPEC_ALL RH_SLICES_EMBED) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[poly_vars; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `m:(X+Y)->num` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `m:(X+Y)->num` (CONJUNCT2 RH_SERIES_BLOCKS_SUM_INDEX_INV)) THEN
  SPEC_TAC(`rh_series_blocks_sum_index_inv (m:(X+Y)->num)`, `st:(X->num)#(Y->num)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:X->num`; `e:Y->num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `~(rh_slices_embed (P:(Y->num)->(X->num)->K)
        (rh_series_blocks_sum_index (s:X->num,e:Y->num)) = ring_0 k)` THEN
  REWRITE_TAC[rh_slices_embed; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM] THEN
  DISCH_TAC THEN REWRITE_TAC[RH_BOSE_SUBSTITUTE_INDEX_VARS] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:X->bool) SUBSET X0 /\ (t:Y->bool) SUBSET Y0
    ==> IMAGE (INL:X->X+Y) s UNION IMAGE (INR:Y->X+Y) t SUBSET
        IMAGE INL X0 UNION IMAGE INR Y0`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_SUBSTITUTE_POWSER_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `(P:(Y->num)->(X->num)->K) e`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `P IN ring_carrier (poly_ring (powser_ring (k:K ring) (X0:X->bool))
                                       (Y0:Y->bool))` THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial; ring_powerseries];
    MP_TAC(ISPECL [`powser_ring (k:K ring) (X0:X->bool)`; `Y0:Y->bool`;
                   `P:(Y->num)->(X->num)->K`; `e:Y->num`]
                  RH_BOSE_SUBSTITUTE_POWSER_SUPPORT) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `P IN ring_carrier (poly_ring (powser_ring (k:K ring) (X0:X->bool))
                                         (Y0:Y->bool))` THEN
      ASM_SIMP_TAC[POLY_RING_CLAUSES; POWSER_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
      ASM_SMT_TAC[POWSER_RING_CLAUSES; poly_0; poly_const]]]);;

let RH_BOSE_SUBSTITUTE_POWSER_SUBRING_EQ = prove
 (`!(k:K ring) (W:X->bool).
        powser_ring k W =
        subring_generated (powser_ring k (:X)) (ring_carrier (powser_ring k W))`,
  ASM_SMT_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING; RH_BOSE_SB_POWSER_SUBRING;
    SUBRING_GENERATED; POWSER_RING_CLAUSES]);;

let RH_BOSE_SUBSTITUTE_SMALL_OPS = prove
 (`!(k:K ring) (X0:X->bool) (Y0:Y->bool).
        (!c. poly_const (powser_ring k X0) c =
             (poly_const (powser_ring k (:X)) c:(Y->num)->(X->num)->K)) /\
        (!y. poly_var (powser_ring k X0) y =
             (poly_var (powser_ring k (:X)) y:(Y->num)->(X->num)->K)) /\
        (!p q. ring_add (poly_ring (powser_ring k X0) Y0) p q =
               ring_add (poly_ring (powser_ring k (:X)) (:Y)) p q) /\
        (!p q. p IN ring_carrier (poly_ring (powser_ring k X0) Y0) /\
               q IN ring_carrier (poly_ring (powser_ring k X0) Y0)
               ==> ring_mul (poly_ring (powser_ring k X0) Y0) p q =
                   ring_mul (poly_ring (powser_ring k (:X)) (:Y)) p q)`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[poly_const; POWSER_RING_CLAUSES];
    REWRITE_TAC[poly_var; POWSER_RING_CLAUSES];
    REWRITE_TAC[POLY_RING_CLAUSES; poly_add; POWSER_RING_CLAUSES];
    ASM_SMT_TAC[POLY_RING_CLAUSES; RH_BOSE_SUBSTITUTE_POWSER_SUBRING_EQ;
      POLY_SUBRING_GENERATED_MUL]]);;

let RH_BOSE_SUBSTITUTE_SHIFT_POLY_LOCAL = prove
 (`!(k:K ring) (a:Y->(X->num)->K) f (X0:X->bool) (Y0:Y->bool).
        (!y. a y IN ring_carrier(powser_ring k (:X))) /\
        ring_homomorphism(powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0),
                          powser_ring k (:X+Y)) f /\
        (!p. p IN ring_carrier(powser_ring k X0)
             ==> f (rh_mv_rename k (INL:X->X+Y) p) = rh_mv_rename k INL p) /\
        (!y. y IN Y0
             ==> f (poly_var k (INR y)) =
                 poly_add k (poly_var k (INR y)) (rh_mv_rename k INL (a y)))
        ==> !P. P IN ring_carrier(poly_ring (powser_ring k X0) Y0)
                ==> rh_slices_embed
                      (tr_mv_polynomial_translate (powser_ring k (:X)) a P) =
                    f (rh_slices_embed P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `(:Y)`; `a:Y->(X->num)->K`]
                TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  MP_TAC(SPEC_ALL RH_SLICES_EMBED) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[CONJUNCT2 POWSER_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    ASSUME_TAC(REWRITE_RULE[CONJUNCT2 POWSER_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  UNDISCH_TAC
   `ring_homomorphism(powser_ring (k:K ring) (IMAGE INL (X0:X->bool) UNION IMAGE INR (Y0:Y->bool)),
                      powser_ring k (:X+Y)) f` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[CONJUNCT2 POWSER_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    ASSUME_TAC(REWRITE_RULE[CONJUNCT2 POWSER_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  ONCE_REWRITE_TAC[RH_BOSE_SUBSTITUTE_SMALL_OPS] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(X->num)->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:(X->num)->K) IN ring_carrier (powser_ring k (:X))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(c:(X->num)->K) IN ring_carrier (powser_ring k X0)` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_C; RH_SLICES_EMBED_C];
    X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_X; RH_SLICES_EMBED_X] THEN
    SUBGOAL_THEN
     `poly_add (powser_ring (k:K ring) (:X))
        (poly_const (powser_ring k (:X)) ((a:Y->(X->num)->K) y))
        (poly_var (powser_ring k (:X)) y) =
      ring_add (poly_ring (powser_ring k (:X)) (:Y))
        (poly_const (powser_ring k (:X)) (a y))
        (poly_var (powser_ring k (:X)) y)`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ASSUME `!x y. x IN ring_carrier (poly_ring (powser_ring (k:K ring) (:X)) (:Y)) /\
                     y IN ring_carrier (poly_ring (powser_ring k (:X)) (:Y))
                     ==> rh_slices_embed (ring_add (poly_ring (powser_ring k (:X)) (:Y)) x y) =
                         poly_add k (rh_slices_embed x) (rh_slices_embed y):((X+Y)->num)->K`) o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RH_SLICES_EMBED_C; RH_SLICES_EMBED_X] THEN
    MATCH_MP_TAC(REWRITE_RULE[POWSER_RING] (ISPEC
      `powser_ring (k:K ring) (:X+Y)` RING_ADD_SYM)) THEN
    ASM_SIMP_TAC[GSYM POWSER_RING; RH_SLICES_RENAME_IN] THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR];
    ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_EMBED_LOCAL; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_SMALL_OPS; RH_BOSE_SUBSTITUTE_EMBED_LOCAL;
      RING_HOMOMORPHISM_IN_CARRIER]]);;

let RH_BOSE_SUBSTITUTE_SUM_SMALL = prove
 (`!(k:K ring) (X0:X->bool) (Y0:Y->bool) (E:(Y->num)->bool) g.
        FINITE E /\
        (!e. e IN E ==> g e IN ring_carrier (poly_ring (powser_ring k X0) Y0))
        ==> ring_sum (poly_ring (powser_ring k (:X)) (:Y)) E g IN
            ring_carrier (poly_ring (powser_ring k X0) Y0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES] THEN
    SUBGOAL_THEN
     `ring_0 (poly_ring (powser_ring (k:K ring) (:X)) (:Y)) =
      (ring_0 (poly_ring (powser_ring k X0) Y0):(Y->num)->(X->num)->K)`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_const; POWSER_RING_CLAUSES];
      REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:Y->num`; `s:(Y->num)->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `g:(Y->num)->(Y->num)->(X->num)->K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  REWRITE_TAC[ISPECL [`k:K ring`; `X0:X->bool`; `Y0:Y->bool`]
                (GSYM RH_BOSE_SUBSTITUTE_SMALL_OPS)] THEN
  ASM_SMT_TAC[RING_ADD]);;

let RH_BOSE_SUBSTITUTE_MONO_SMALL = prove
 (`!(k:K ring) (X0:X->bool) (Y0:Y->bool) FF e.
        FF IN ring_carrier (powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0)) /\
        FINITE (monomial_vars e)
        ==> tr_mv_polynomial_monomial (powser_ring k (:X)) e
              (rh_slices_slice FF e) IN
            ring_carrier (poly_ring (powser_ring k X0) Y0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `monomial_vars (e:Y->num) SUBSET Y0` THENL
   [SUBGOAL_THEN
     `tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) e
        (rh_slices_slice (FF:((X+Y)->num)->K) e) =
      tr_mv_polynomial_monomial (powser_ring k X0) e (rh_slices_slice FF e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[tr_mv_polynomial_monomial; POWSER_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RH_BOSE_SUBSTITUTE_SLICE_LOCAL];
    ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_SLICE_LOCAL] THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) (e:Y->num)
        (ring_0 (powser_ring k (:X))) =
      ring_0 (poly_ring (powser_ring k X0) Y0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[tr_mv_polynomial_monomial; POLY_RING_CLAUSES; poly_0;
                  poly_const; POWSER_RING_CLAUSES; COND_ID];
      REWRITE_TAC[RING_0]]]);;

let RH_BOSE_SUBSTITUTE_HAS_SHIFT_LOCAL = prove
 (`!(k:K ring) (a:Y->(X->num)->K) f FF (X0:X->bool) (Y0:Y->bool).
        (!y. a y IN ring_carrier(powser_ring k (:X))) /\
        ring_homomorphism(powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0),
                          powser_ring k (:X+Y)) f /\
        (!m. FINITE(monomial_vars m)
             ==> ?S. FINITE S /\
                     !GG. GG IN ring_carrier
                            (powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0)) /\
                          (!n. n IN S ==> GG n = FF n)
                          ==> f GG m = f FF m) /\
        (!p. p IN ring_carrier(powser_ring k X0)
             ==> f (rh_mv_rename k (INL:X->X+Y) p) = rh_mv_rename k INL p) /\
        (!y. y IN Y0
             ==> f (poly_var k (INR y)) =
                 poly_add k (poly_var k (INR y)) (rh_mv_rename k INL (a y))) /\
        FF IN ring_carrier(powser_ring k (IMAGE INL X0 UNION IMAGE INR Y0))
        ==> rh_slices_has_shift k a FF (f FF)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_SHIFT_POLY_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "poly") THEN
  SUBGOAL_THEN `FF IN ring_carrier(powser_ring (k:K ring) (:X+Y))` ASSUME_TAC THENL
   [UNDISCH_TAC `FF IN ring_carrier(powser_ring (k:K ring)
                    (IMAGE INL (X0:X->bool) UNION IMAGE INR (Y0:Y->bool)))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[rh_slices_has_shift; rh_slices_has_sum] THEN
  X_GEN_TAC `m:(X+Y)->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:(X+Y)->num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:((X+Y)->num)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  ABBREV_TAC
   `E = {t:Y->num | t IN IMAGE (\n:(X+Y)->num.
                               SND(rh_series_blocks_sum_index_inv n))
                             (S:((X+Y)->num)->bool) /\
                    FINITE(monomial_vars t)}` THEN
  SUBGOAL_THEN `FINITE(E:(Y->num)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `FF:((X+Y)->num)->K`]
    RH_PRESSURE_SPLIT_RIGHT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. rh_slices_slice (FF:((X+Y)->num)->K) n IN
        ring_carrier(powser_ring k (:X))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[rh_slices_slice] THEN
    UNDISCH_TAC
     `rh_series_blocks_sum_equiv_right (FF:((X+Y)->num)->K) IN
      ring_carrier (powser_ring (powser_ring k (:X)) (:Y))` THEN
    ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC
   `FAM = \e:Y->num. rh_slices_embed
            (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
               (a:Y->(X->num)->K)
               (tr_mv_polynomial_monomial (powser_ring k (:X)) e
                  (rh_slices_slice (FF:((X+Y)->num)->K) e))) m` THEN
  SUBGOAL_THEN
   `!e:Y->num. rh_slices_embed
            (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
               (a:Y->(X->num)->K)
               (tr_mv_polynomial_monomial (powser_ring k (:X)) e
                  (rh_slices_slice (FF:((X+Y)->num)->K) e))) m = FAM e`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "FAM" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!E'. FINITE E' /\ E SUBSET E' /\
         (!e:Y->num. e IN E' ==> FINITE(monomial_vars e))
         ==> (f:(((X+Y)->num)->K)->((X+Y)->num)->K) FF m =
             ring_sum (k:K ring) E' FAM`
  (LABEL_TAC "claim") THENL
   [X_GEN_TAC `E':(Y->num)->bool` THEN STRIP_TAC THEN
    ABBREV_TAC
     `P = ring_sum (poly_ring (powser_ring (k:K ring) (:X)) (:Y)) E'
            (\e:Y->num. tr_mv_polynomial_monomial (powser_ring k (:X)) e
                          (rh_slices_slice (FF:((X+Y)->num)->K) e))` THEN
    SUBGOAL_THEN
     `!e:Y->num. e IN E'
           ==> tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) e
                 (rh_slices_slice (FF:((X+Y)->num)->K) e) IN
               ring_carrier(poly_ring (powser_ring k (:X)) (:Y))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(Y->num)->(X->num)->K) IN
      ring_carrier(poly_ring (powser_ring k (X0:X->bool)) (Y0:Y->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_SUM_SMALL; RH_BOSE_SUBSTITUTE_MONO_SMALL];
      ALL_TAC] THEN
    SUBGOAL_THEN
   `!n. n IN S ==> rh_slices_embed (P:(Y->num)->(X->num)->K) n =
                   (FF:((X+Y)->num)->K) n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:(X+Y)->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `rh_series_blocks_sum_index
        (FST(rh_series_blocks_sum_index_inv n),
         SND(rh_series_blocks_sum_index_inv n)) = (n:(X+Y)->num)`
    (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
     [REWRITE_TAC[RH_SERIES_BLOCKS_SUM_INDEX_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `SND(rh_series_blocks_sum_index_inv (n:(X+Y)->num)) IN
                  IMAGE (\n:(X+Y)->num. SND(rh_series_blocks_sum_index_inv n)) S`
    MP_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    SPEC_TAC(`FST(rh_series_blocks_sum_index_inv (n:(X+Y)->num))`,`s:X->num`) THEN
    SPEC_TAC(`SND(rh_series_blocks_sum_index_inv (n:(X+Y)->num))`,`t:Y->num`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[rh_slices_embed; RH_PRESSURE_SPLIT_RIGHT_COEFF_SYMM] THEN
    REWRITE_TAC[RH_SLICES_COEFF_FLAT] THEN
    EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
      rator o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_SUM_DELTA] THEN
    COND_CASES_TAC THEN
  ASM_REWRITE_TAC[POWSER_RING; poly_0; poly_const; COND_ID] THEN
  SUBGOAL_THEN `~FINITE(monomial_vars(t:Y->num))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(t:Y->num) IN E` MP_TAC THENL
     [EXPAND_TAC "E" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RH_SLICES_COEFF_FLAT] THEN CONV_TAC SYM_CONV THEN
  UNDISCH_TAC `(FF:((X+Y)->num)->K) IN ring_carrier(powser_ring k (:X+Y))` THEN
  ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; INFINITE; RH_SERIES_BLOCKS_FINITE_VARS];
    ALL_TAC] THEN
    USE_THEN "cont" (MP_TAC o SPEC `rh_slices_embed (P:(Y->num)->(X->num)->K)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_EMBED_LOCAL];
                  DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "poly" (MP_TAC o SPEC `P:(Y->num)->(X->num)->K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  EXPAND_TAC "P" THEN
  MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `(:Y)`;
                 `a:Y->(X->num)->K`] TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\e:Y->num. tr_mv_polynomial_monomial (powser_ring (k:K ring) (:X)) e
                  (rh_slices_slice (FF:((X+Y)->num)->K) e)`;
    `E':(Y->num)->bool`]
   (MATCH_MP (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_SUM) (ASSUME
     `ring_homomorphism
      (poly_ring (powser_ring k (:X)) (:Y),
       poly_ring (powser_ring k (:X)) (:Y))
      (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
         (a:Y->(X->num)->K))`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring (powser_ring (k:K ring) (:X)) (:Y))
        ==> tr_mv_polynomial_translate (powser_ring k (:X))
              (a:Y->(X->num)->K) q IN
            ring_carrier(poly_ring (powser_ring k (:X)) (:Y))`
  (LABEL_TAC "trin") THENL
   [UNDISCH_TAC
     `ring_homomorphism
      (poly_ring (powser_ring k (:X)) (:Y),
       poly_ring (powser_ring k (:X)) (:Y))
      (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
         (a:Y->(X->num)->K))` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
       (a:Y->(X->num)->K) o
     (\e:Y->num. tr_mv_polynomial_monomial (powser_ring k (:X)) e
                  (rh_slices_slice (FF:((X+Y)->num)->K) e))`;
    `E':(Y->num)->bool`]
   (MATCH_MP (INST_TYPE [`:J`,`:K`] RING_HOMOMORPHISM_SUM)
     (SPEC_ALL RH_SLICES_EMBED))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `(:X+Y)`; `E':(Y->num)->bool`;
    `rh_slices_embed o
     (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
       (a:Y->(X->num)->K) o
      (\e:Y->num. tr_mv_polynomial_monomial (powser_ring k (:X)) e
                  (rh_slices_slice (FF:((X+Y)->num)->K) e)))`;
    `m:(X+Y)->num`]
   RH_SLICES_POWSER_SUM_COEFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_SLICES_EMBED) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "FAM" THEN REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:Y->num. FINITE(monomial_vars e) ==> FAM e IN ring_carrier (k:K ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:Y->num` THEN DISCH_TAC THEN EXPAND_TAC "FAM" THEN
    SUBGOAL_THEN
     `rh_slices_embed
        (tr_mv_polynomial_translate (powser_ring (k:K ring) (:X))
           (a:Y->(X->num)->K)
           (tr_mv_polynomial_monomial (powser_ring k (:X)) e
              (rh_slices_slice (FF:((X+Y)->num)->K) e))) IN
      ring_carrier(powser_ring k (:X+Y))`
    MP_TAC THENL
     [MP_TAC(SPEC_ALL RH_SLICES_EMBED) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`powser_ring (k:K ring) (:X)`; `(:Y)`;
                     `a:Y->(X->num)->K`]
        TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
      ASM_SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(E:(Y->num)->bool) SUBSET {e | FINITE(monomial_vars e)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:Y->num. FINITE(monomial_vars e) /\ ~(e IN E) ==> FAM e = ring_0 (k:K ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:Y->num` THEN STRIP_TAC THEN
    USE_THEN "claim" (MP_TAC o SPEC `E:(Y->num)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM SET_TAC[]; DISCH_TAC] THEN
    USE_THEN "claim" (MP_TAC o SPEC `(e:Y->num) INSERT E`) THEN
    ASM_SMT_TAC[FINITE_INSERT; RING_SUM_CLAUSES; RING_ADD_EQ_RIGHT; RING_SUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `E:(Y->num)->bool` THEN
    ASM_SMT_TAC[];
    CONV_TAC SYM_CONV THEN
    USE_THEN "claim" (MP_TAC o SPEC `E:(Y->num)->bool`) THEN
    ASM_SMT_TAC[RING_SUM_SUPERSET]]);;

(* ------------------------------------------------------------------------- *)
(* The substitution of the shift variables between the code renamings.       *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_SUBSTITUTE_PUSH_CONG = prove
 (`!(f:X->Y) g m. (!x. ~(m x = 0) ==> f x = g x)
                  ==> rh_mv_push f m = rh_mv_push g m`,
  MATCH_ACCEPT_TAC RH_BOSE_YONEDA_PUSH_CONG);;

let RH_BOSE_SUBSTITUTE_RENAME_CONG = prove
 (`!(r:A ring) (f:X->Y) g (Xs:X->bool) p.
        poly_vars r p SUBSET Xs /\ (!x. x IN Xs ==> f x = g x)
        ==> rh_mv_rename r f p = rh_mv_rename r g p`,
  MATCH_ACCEPT_TAC RH_BOSE_YONEDA_RENAME_CONG);;

let RH_BOSE_SUBSTITUTE_CODE = prove
 (`!d. (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y)
       ==> (!v. ixcase INL INR (d v) = v:idx+idx) /\
           ixcase INL INR o d = (I:idx+idx->idx+idx)`,
  ASM_SIMP_TAC[FORALL_SUM_THM; TR_BASIC_IXCASE; FUN_EQ_THM; o_THM; I_THM]);;

let RH_BOSE_SUBSTITUTE_PUSH_CODE = prove
 (`!d (n:idx->num).
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        FINITE (monomial_vars n) /\ (!i. ~(n i = 0) ==> ?v. i = d v)
        ==> rh_mv_push d (rh_mv_push (ixcase INL INR) n) = n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_SUBSTITUTE_CODE o
    CONJ (ASSUME `!x. (d:idx+idx->idx) (INL x) = ixinl x`)) THEN
  ASM_SIMP_TAC[RH_MV_PUSH_PUSH] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM RH_MV_PUSH_I] THEN
  ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_PUSH_CONG; o_THM; I_THM]);;

let RH_BOSE_SUBSTITUTE_RENAME_D_APPLY = prove
 (`!(k:K ring) d (GG:((idx+idx)->num)->K) n.
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        ring_powerseries k GG /\ FINITE (monomial_vars n) /\
        (!i. ~(n i = 0) ==> ?v. i = d v)
        ==> rh_mv_rename k d GG n = GG (rh_mv_push (ixcase INL INR) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_SUBSTITUTE_CODE o
    CONJ (ASSUME `!x. (d:idx+idx->idx) (INL x) = ixinl x`)) THEN
  REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
  SUBGOAL_THEN
   `{m | FINITE (monomial_vars m) /\ rh_mv_push d m = n /\
         ~((GG:((idx+idx)->num)->K) m = ring_0 k)} =
    if GG (rh_mv_push (ixcase INL INR) n) = ring_0 k then {}
    else {rh_mv_push (ixcase INL INR) n}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_SING; RH_MV_PUSH_PUSH; RH_MV_PUSH_I;
     RH_MV_PUSH_FINITE; RH_BOSE_SUBSTITUTE_PUSH_CODE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RING_SUM_SING; ring_powerseries]);;

let RH_BOSE_SUBSTITUTE_RENAME_C_APPLY = prove
 (`!(k:K ring) d (P:(idx->num)->K) m.
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        ring_powerseries k P /\
        (!n. ~(P n = ring_0 k) ==> !i. ~(n i = 0) ==> ?v. i = d v) /\
        FINITE (monomial_vars m)
        ==> rh_mv_rename k (ixcase INL INR) P m = P (rh_mv_push d m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BOSE_SUBSTITUTE_CODE o
    CONJ (ASSUME `!x. (d:idx+idx->idx) (INL x) = ixinl x`)) THEN
  REWRITE_TAC[RH_MV_RENAME_SUPPORT] THEN
  SUBGOAL_THEN
   `{n | FINITE (monomial_vars n) /\ rh_mv_push (ixcase INL INR) n = m /\
         ~((P:(idx->num)->K) n = ring_0 k)} =
    if P (rh_mv_push d m) = ring_0 k then {} else {rh_mv_push d m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[RH_BOSE_SUBSTITUTE_PUSH_CODE;
     RH_MV_PUSH_FINITE; RH_MV_PUSH_PUSH; RH_MV_PUSH_I];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RING_SUM_SING; ring_powerseries]);;

let RH_BOSE_SUBSTITUTE_CODOMAIN = prove
 (`!(R:A ring) (k:K ring) f (W:V->bool).
        ring_homomorphism (R,powser_ring k (:V)) f /\
        (!x. x IN ring_carrier R ==> f x IN ring_carrier (powser_ring k W))
        ==> ring_homomorphism (R,powser_ring k W) f`,
  ASM_SIMP_TAC[RING_HOMOMORPHISM; POWSER_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE]);;

let RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS = prove
 (`!(k:K ring) Ls Xs Ys zk l.
        FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k)
        ==> (!i. i IN ixsum Xs Ys
                 ==> rh_signal_shift_var k Ls zk i l IN
                     ring_carrier (powser_ring k (ixsum Xs Ys)) /\
                     rh_signal_shift_var k Ls zk i l IN
                     ring_carrier (powser_ring k (:idx)) /\
                     ?N. ring_pow k (rh_signal_shift_var k Ls zk i l monomial_1) N =
                         ring_0 k) /\
            ring_homomorphism (powser_ring k (ixsum Xs Ys),powser_ring k (ixsum Xs Ys))
              (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `zk:idx->idx->(idx->num)->K`; `l:idx`]
                RH_BOSE_SB_SHIFT_VAR_SUBST_OK) THEN
  ASM_SMT_TAC[POLY_IN_POWSER_RING; RH_BOSE_SB_SHIFT_VAR_POLY; RH_BOSE_SUBSTITUTE_CODOMAIN;
    RH_BOSE_MV_SUBST_HOM; TR_BASIC_FINITE_IXSUM; RH_BOSE_SB_SUBST_IN_VARS]);;

let RH_BOSE_SUBSTITUTE_F_HOM = prove
 (`!(k:K ring) Ls Xs Ys zk l d.
        FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k) /\
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y)
        ==> ring_homomorphism
              (powser_ring k (IMAGE INL Xs UNION IMAGE INR Ys),
               powser_ring k (:idx+idx))
              (\F. rh_mv_rename k (ixcase INL INR)
                     (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                        (rh_mv_rename k d F)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\F. rh_mv_rename (k:K ring) (ixcase INL INR)
           (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
              (rh_mv_rename k (d:idx+idx->idx) F))) =
    rh_mv_rename k (ixcase INL INR) o
    (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l) o rh_mv_rename k d)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (k:K ring) (ixsum (Xs:idx->bool) Ys)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (k:K ring) (ixsum (Xs:idx->bool) Ys)` THEN
    ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS; RH_MV_RENAME_POWSER_HOM; FINITE_UNION;
      FINITE_IMAGE; FORALL_IN_UNION; FORALL_IN_IMAGE; TR_BASIC_IXINL_IN_IXSUM];
    ASM_SIMP_TAC[RH_MV_RENAME_POWSER_HOM; TR_BASIC_FINITE_IXSUM; IN_UNIV]]);;

let RH_BOSE_SUBSTITUTE_CODES = prove
 (`!d (Xs:idx->bool) Ys i.
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        i IN ixsum Xs Ys
        ==> ?v. i = d v`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_SUBSTITUTE_F_CONT = prove
 (`!(k:K ring) Ls Xs Ys zk l d FF m.
        FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k) /\
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        FF IN ring_carrier (powser_ring k (IMAGE INL Xs UNION IMAGE INR Ys)) /\
        FINITE (monomial_vars m)
        ==> ?S. FINITE S /\
                !GG. GG IN ring_carrier
                       (powser_ring k (IMAGE INL Xs UNION IMAGE INR Ys)) /\
                     (!n. n IN S ==> GG n = FF n)
                     ==> rh_mv_rename k (ixcase INL INR)
                           (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                              (rh_mv_rename k d GG)) m =
                         rh_mv_rename k (ixcase INL INR)
                           (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                              (rh_mv_rename k d FF)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
                                     SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_exists t)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_TAC `NN:idx->num`) THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (powser_ring (k:K ring) (IMAGE INL (Xs:idx->bool) UNION IMAGE INR (Ys:idx->bool)),
       powser_ring k (ixsum Xs Ys)) (rh_mv_rename k (d:idx+idx->idx))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_MV_RENAME_POWSER_HOM; FINITE_UNION; FINITE_IMAGE; FORALL_IN_UNION;
      FORALL_IN_IMAGE; TR_BASIC_IXINL_IN_IXSUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. G IN ring_carrier
          (powser_ring (k:K ring) (IMAGE INL (Xs:idx->bool) UNION IMAGE INR (Ys:idx->bool)))
        ==> rh_mv_rename k (d:idx+idx->idx) G IN ring_carrier (powser_ring k (ixsum Xs Ys)) /\
            rh_mv_rename k (ixcase INL INR)
              (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                 (rh_mv_rename k d G)) m =
            rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
              (rh_mv_rename k d G) (rh_mv_push d m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `G:((idx+idx)->num)->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `rh_mv_subst (k:K ring) (\i. rh_signal_shift_var k Ls zk i l)
        (rh_mv_rename k (d:idx+idx->idx) G) IN
      ring_carrier (powser_ring k (ixsum (Xs:idx->bool) Ys))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_BOSE_SUBSTITUTE_RENAME_C_APPLY THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `rh_mv_subst (k:K ring) (\i. rh_signal_shift_var k Ls zk i l)
          (rh_mv_rename k (d:idx+idx->idx) G) IN
        ring_carrier (powser_ring k (ixsum (Xs:idx->bool) Ys))` THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
      X_GEN_TAC `n:idx->num` THEN DISCH_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_BOSE_SUBSTITUTE_CODES THEN
      MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:K ring`; `ixsum (Xs:idx->bool) Ys`;
        `rh_mv_subst (k:K ring) (\i. rh_signal_shift_var k Ls zk i l)
           (rh_mv_rename k (d:idx+idx->idx) G)`; `n:idx->num`]
        RH_BOSE_SUBSTITUTE_POWSER_SUPPORT) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC `KK = nsum (ixsum (Xs:idx->bool) Ys)
                     (\x. (NN:idx->num) x + monomial_deg (rh_mv_push (d:idx+idx->idx) m))` THEN
  EXISTS_TAC `IMAGE (rh_mv_push (ixcase INL INR:idx->idx+idx))
                {n:idx->num | monomial_vars n SUBSET ixsum (Xs:idx->bool) Ys /\
                              monomial_deg n <= KK}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; RH_BOSE_MV_SUBST_FINITE_DEG; TR_BASIC_FINITE_IXSUM];
    ALL_TAC] THEN
  X_GEN_TAC `GG:((idx+idx)->num)->K` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_BOSE_MV_SUBST_TRUNC_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`ixsum (Xs:idx->bool) Ys`; `NN:idx->num`;
    `monomial_deg (rh_mv_push (d:idx+idx->idx) m)`; `KK:num`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_MV_PUSH_FINITE; LE_REFL] THEN
  X_GEN_TAC `n:idx->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ~((n:idx->num) i = 0) ==> ?v. i = (d:idx+idx->idx) v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_CODES THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_RENAME_D_APPLY) THEN
  MP_TAC(ISPECL [`k:K ring`; `d:idx+idx->idx`; `FF:((idx+idx)->num)->K`; `n:idx->num`]
                RH_BOSE_SUBSTITUTE_RENAME_D_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_powerseries (k:K ring) (FF:((idx+idx)->num)->K) /\
                ring_powerseries k (GG:((idx+idx)->num)->K)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(GG:((idx+idx)->num)->K) IN ring_carrier
         (powser_ring k (IMAGE INL (Xs:idx->bool) UNION
                         IMAGE INR (Ys:idx->bool)))`;
      `(FF:((idx+idx)->num)->K) IN ring_carrier
         (powser_ring k (IMAGE INL (Xs:idx->bool) UNION
                         IMAGE INR (Ys:idx->bool)))`] THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[IN_IMAGE]);;

let RH_BOSE_SUBSTITUTE_SHIFT_VAR_AT = prove
 (`!(k:K ring) Ls zk l.
        l IN Ls
        ==> (!x. rh_signal_shift_var k Ls zk (ixinl x) l = poly_var k (ixinl x)) /\
            (!y. rh_signal_shift_var k Ls zk (ixinr y) l =
                 poly_add k (poly_var k (ixinr y)) (rh_mv_rename k ixinl (zk y l)))`,
  SIMP_TAC[rh_signal_shift_var; TR_BASIC_IXCASE; rh_signal_var; RESTRICTION;
           RH_SIGNAL_RING; rh_signal_rename]);;

let RH_BOSE_SUBSTITUTE_F_INL = prove
 (`!(k:K ring) Ls Xs Ys zk l d p.
        FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k) /\
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        p IN ring_carrier (powser_ring k Xs)
        ==> rh_mv_rename k (ixcase INL INR)
              (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                 (rh_mv_rename k d (rh_mv_rename k (INL:idx->idx+idx) p))) =
            rh_mv_rename k INL p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_powerseries (k:K ring) (p:(idx->num)->K) /\
                poly_vars k p SUBSET Xs`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(idx->num)->K) IN ring_carrier (powser_ring k Xs)` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_mv_rename (k:K ring) (d:idx+idx->idx) (rh_mv_rename k INL p) =
    rh_mv_rename k ixinl p`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POWSER] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_mv_subst (k:K ring) (\i. rh_signal_shift_var k Ls zk i l)
      (rh_mv_rename k ixinl p) = rh_mv_rename k ixinl p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_SERIES_BLOCKS_SUBST_RENAME_OF_EQ THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `ixsum (Xs:idx->bool) Ys`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_SIGNAL_HAS_SUBST_SHIFT_VAR;
      RH_BOSE_SUBSTITUTE_SHIFT_VAR_AT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POWSER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]);;

let RH_BOSE_SUBSTITUTE_F_INR = prove
 (`!(k:K ring) Ls Xs Ys zk l d y.
        FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k) /\
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\ y IN Ys
        ==> rh_mv_rename k (ixcase INL INR)
              (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
                 (rh_mv_rename k d (poly_var k (INR y:idx+idx)))) =
            poly_add k (poly_var k (INR y))
              (rh_mv_rename k (INL:idx->idx+idx) (zk y l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RH_MV_RENAME_VAR] THEN
  MP_TAC(SPEC_ALL RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_BOSE_MV_SUBST_POLY; RING_POLYNOMIAL_VAR; POLY_EXTEND_VAR;
    RING_HOMOMORPHISM_POWSER_CONST; TR_BASIC_IXINL_IN_IXSUM] THEN
  ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_SHIFT_VAR_AT] THEN
  SUBGOAL_THEN `(zk:idx->idx->(idx->num)->K) y l IN ring_carrier (poly_ring k Xs)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `!y. y IN Ys ==> (zk:idx->idx->(idx->num)->K) y IN
                                 ring_carrier (rh_signal_ring k Ls Xs)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (k:K ring) ((zk:idx->idx->(idx->num)->K) y l) /\
                poly_vars k (zk y l) SUBSET Xs`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(zk:idx->idx->(idx->num)->K) y l IN ring_carrier (poly_ring k Xs)` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_MV_RENAME_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_MV_RENAME_IN] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `ixinr y`] RING_POLYNOMIAL_VAR) THEN
      SIMP_TAC[ring_polynomial; ring_powerseries];
      ASM_SIMP_TAC[RH_MV_RENAME_FF_POLY; ETA_AX; RING_POLYNOMIAL_VAR];
      ASM_SIMP_TAC[RH_MV_RENAME_FF_POLY; ETA_AX; RH_MV_RENAME_POLYNOMIAL]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RH_MV_RENAME_VAR; TR_BASIC_IXCASE] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POLY; ETA_AX] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]);;

let RH_BOSE_SUBSTITUTE_SUBST_CONG = prove
 (`!(r:A ring) (a:X->(Y->num)->A) a' V f.
        f IN ring_carrier (powser_ring r V) /\ (!x. x IN V ==> a x = a' x)
        ==> rh_mv_subst r a f = rh_mv_subst r a' f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_mv_subst; FUN_EQ_THM] THEN
  X_GEN_TAC `m:Y->num` THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `n:X->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(f:(X->num)->A) n = ring_0 r` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!b:X->(Y->num)->A.
        ring_product (powser_ring r (:Y)) (monomial_vars n)
          (\x. ring_pow (powser_ring r (:Y)) (b x) (n x)) m IN ring_carrier r`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`powser_ring (r:A ring) (:Y)`; `monomial_vars (n:X->num)`;
                     `\x. ring_pow (powser_ring (r:A ring) (:Y)) ((b:X->(Y->num)->A) x)
                            ((n:X->num) x)`] RING_PRODUCT) THEN
      SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; ring_powerseries];
      ASM_SIMP_TAC[RING_MUL_LZERO]];
    AP_TERM_TAC THEN AP_THM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ;
      RH_BOSE_SUBSTITUTE_POWSER_SUPPORT]]);;

let RH_BOSE_SUBSTITUTE_WEIGHT_SHIFT_IN = prove
 (`!(k:K ring) Ls Xs Ys zk w.
        FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys ==> zk y IN ring_carrier (rh_signal_ring k Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> zk y l monomial_1 = ring_0 k) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))
        ==> rh_bose_weight_shift k Ls zk w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  SIMP_TAC[RH_TAG_PAIRED_WEIGHT_SHIFT_IN]);;

let RH_BOSE_SUBSTITUTE_F_RENAME_C = prove
 (`!(k:K ring) (Xs:idx->bool) Ys d W.
        FINITE Xs /\ FINITE Ys /\
        (!x. d (INL x) = ixinl x) /\ (!y. d (INR y) = ixinr y) /\
        W IN ring_carrier (powser_ring k (ixsum Xs Ys))
        ==> rh_mv_rename k (ixcase INL INR:idx->idx+idx) W IN
            ring_carrier (powser_ring k (IMAGE INL Xs UNION IMAGE INR Ys)) /\
            rh_mv_rename k (d:idx+idx->idx) (rh_mv_rename k (ixcase INL INR) W) = W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (k:K ring) (ixsum (Xs:idx->bool) Ys)` THEN
    ASM_SMT_TAC[RH_MV_RENAME_POWSER_HOM; TR_BASIC_FINITE_IXSUM; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE;
      IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_powerseries (k:K ring) (W:(idx->num)->K) /\
                poly_vars k W SUBSET ixsum Xs Ys`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(W:(idx->num)->K) IN ring_carrier (powser_ring k (ixsum Xs Ys))` THEN
    SIMP_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `ixcase INL INR:idx->idx+idx`; `d:idx+idx->idx`;
                 `W:(idx->num)->K`] RH_MV_RENAME_RENAME) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_MV_RENAME_FF_POWSER THEN
    EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_MV_RENAME_ID; RH_BOSE_SUBSTITUTE_RENAME_CONG; TR_BASIC_IN_IXSUM; o_THM; I_THM;
    TR_BASIC_IXCASE]);;

let RH_BOSE_SUBSTITUTE_HAS_SHIFT_GEN = prove
 (`!(r:A ring) (k:B ring) pr Ls Xs Ys z w l p.
        rh_pricing r k pr /\ FINITE Xs /\ FINITE Ys /\ l IN Ls /\
        (!y. z y IN ring_carrier (rh_signal_ring r Ls Xs)) /\
        (!y l. y IN Ys /\ l IN Ls ==> z y l monomial_1 = ring_0 r) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys)) /\
        p IN ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))
        ==> rh_slices_has_shift k (\y. rh_bose_series pr l (z y))
              (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                 (poly_mul k (w l) (rh_bose_series pr l p)))
              (rh_mv_rename k (ixcase INL INR:idx->idx+idx)
                 (poly_mul k
                    (rh_bose_weight_shift k Ls
                       (\y. rh_signal_map Ls (rh_pricing_map pr) (z y)) w l)
                    (rh_bose_series pr l (rh_signal_shift r Ls z p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ABBREV_TAC `zk = \y. rh_signal_map (Ls:idx->bool)
                     (rh_pricing_map (pr:pricing))
                     ((z:idx->idx->(idx->num)->A) y)` THEN
  SUBGOAL_THEN `!y. (zk:idx->idx->(idx->num)->B) y IN
                    ring_carrier (rh_signal_ring k (Ls:idx->bool) (Xs:idx->bool))`
  (LABEL_TAC "zk") THENL
   [EXPAND_TAC "zk" THEN GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y l. y IN Ys /\ l IN Ls
          ==> (zk:idx->idx->(idx->num)->B) y l monomial_1 = ring_0 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "zk" THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. rh_bose_series pr l ((z:idx->idx->(idx->num)->A) y)) =
                (\y. (zk:idx->idx->(idx->num)->B) y l)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SERIES_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_map (Ls:idx->bool) (rh_pricing_map pr) (p:idx->(idx->num)->A) IN
    ring_carrier (rh_signal_ring (k:B ring) Ls (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (ixsum (Xs:idx->bool) Ys)` THEN
    ASM_SIMP_TAC[RH_SIGNAL_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_series pr l (p:idx->(idx->num)->A) IN
    ring_carrier (powser_ring (k:B ring) (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_IN_POWSER_RING THEN
    ASM_SIMP_TAC[RH_BOSE_SERIES_DEF] THEN
    UNDISCH_TAC `rh_signal_map (Ls:idx->bool) (rh_pricing_map pr) (p:idx->(idx->num)->A) IN
                 ring_carrier (rh_signal_ring (k:B ring) Ls (ixsum (Xs:idx->bool) Ys))` THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:idx->(idx->num)->B) l IN ring_carrier (powser_ring k (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:idx->(idx->num)->B) IN
                 ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))` THEN
    ASM_SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`; `Ys:idx->bool`;
                 `zk:idx->idx->(idx->num)->B`; `l:idx`]
                RH_BOSE_SUBSTITUTE_SHIFT_VAR_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_mul (k:B ring)
      (rh_bose_weight_shift k Ls (zk:idx->idx->(idx->num)->B) w l)
      (rh_bose_series pr l (rh_signal_shift (r:A ring) Ls z p)) =
    rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
      (poly_mul k ((w:idx->(idx->num)->B) l) (rh_bose_series pr l p))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_BOSE_WEIGHT_SHIFT_APPLY] THEN
    SUBGOAL_THEN
     `rh_bose_series pr l (rh_signal_shift (r:A ring) Ls z (p:idx->(idx->num)->A)) =
      rh_mv_subst (k:B ring) (\i. rh_signal_shift_var k Ls zk i l)
        (rh_bose_series pr l p)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_SERIES_DEF] THEN
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `Ls:idx->bool`; `Xs:idx->bool`;
                     `Ys:idx->bool`; `z:idx->idx->(idx->num)->A`;
                     `rh_pricing_map (pr:pricing)`;
                     `p:idx->(idx->num)->A`] RH_SIGNAL_MAP_SHIFT) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[RH_SIGNAL_SUBST_SHIFT_VAR];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_MV_SUBST_MUL; TR_BASIC_FINITE_IXSUM];
    ALL_TAC] THEN
  ABBREV_TAC `W = poly_mul (k:B ring) ((w:idx->(idx->num)->B) l)
                    (rh_bose_series pr l (p:idx->(idx->num)->A))` THEN
  SUBGOAL_THEN `(W:(idx->num)->B) IN ring_carrier (powser_ring k (ixsum (Xs:idx->bool) Ys))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    SUBGOAL_THEN
     `poly_mul (k:B ring) ((w:idx->(idx->num)->B) l)
        (rh_bose_series pr l (p:idx->(idx->num)->A)) =
      ring_mul (powser_ring k (ixsum (Xs:idx->bool) Ys)) (w l)
        (rh_bose_series pr l p)`
    SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \v:idx+idx. if v = INL (OUTL v) then ixinl (OUTL v) else ixinr (OUTR v)` THEN
  SUBGOAL_THEN `(!x. (d:idx+idx->idx) (INL x) = ixinl x) /\
                (!y. d (INR y) = ixinr y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[OUTL; OUTR; sum_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `Xs:idx->bool`; `Ys:idx->bool`; `d:idx+idx->idx`;
                 `W:(idx->num)->B`] RH_BOSE_SUBSTITUTE_F_RENAME_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> ASSUME_TAC th THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th])) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `\y. (zk:idx->idx->(idx->num)->B) y l`;
    `\F. rh_mv_rename (k:B ring) (ixcase INL INR)
           (rh_mv_subst k (\i. rh_signal_shift_var k Ls zk i l)
              (rh_mv_rename k (d:idx+idx->idx) F))`;
    `rh_mv_rename (k:B ring) (ixcase INL INR:idx->idx+idx) W`;
    `Xs:idx->bool`; `Ys:idx->bool`] RH_BOSE_SUBSTITUTE_HAS_SHIFT_LOCAL) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC POLY_IN_POWSER_RING THEN
    REMOVE_THEN "zk" (MP_TAC o SPEC `y:idx`) THEN
    ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; SUBSET_UNIV];
    ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_F_HOM];
    ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_F_CONT];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_F_INL THEN
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_F_INR THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Shifts by signals with zero constant term.                                *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_SHIFT_LE = prove
 (`!(r:A ring) (k:B ring) pr t TT Xs Ys z w.
        rh_pricing r k pr /\ &0 < t /\
        rh_bose r TT /\ rh_bose_x TT = ixsum Xs Ys /\
        FINITE (rh_bose_l TT) /\ FINITE Xs /\ FINITE Ys /\
        (!y. y IN Ys
             ==> z y IN ring_carrier (rh_signal_ring r (rh_bose_l TT) Xs)) /\
        (!y. y IN Ys
             ==> rh_bose_taps r TT
                   (rh_signal_rename r (rh_bose_l TT) ixinl (z y))
                   (rh_bose_row TT (ixinr y))) /\
        (!y l. y IN Ys /\ l IN rh_bose_l TT ==> z y l monomial_1 = ring_0 r) /\
        w IN ring_carrier (rh_bose_weights k TT)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_shift r TT z) pr t
                 (rh_bose_weight_shift k (rh_bose_l TT)
                    (\y. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr) (z y))
                    w))
              (rh_bose_press k TT pr t w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (r:A ring,k:B ring) (rh_pricing_map pr)`
  ASSUME_TAC THENL [ASM_SMT_TAC[rh_pricing]; ALL_TAC] THEN
  ABBREV_TAC `z0 = \y. if y IN Ys then (z:idx->idx->(idx->num)->A) y
                       else ring_0 (rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool))` THEN
  SUBGOAL_THEN `!y. y IN Ys ==> (z0:idx->idx->(idx->num)->A) y = z y` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. (z0:idx->idx->(idx->num)->A) y IN
                    ring_carrier (rh_signal_ring r (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(GEN_REWRITE_RULE I [rh_bose] (ASSUME `rh_bose (r:A ring) (TT:(A)rh_bose)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_shift (r:A ring) TT z = rh_bose_shift r TT z0` SUBST1_TAC THENL
   [REWRITE_TAC[rh_bose_shift] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_SHIFT_CONG THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:idx` th) THEN
      ASM_REWRITE_TAC[rh_bose_signals] THEN NO_TAC) ORELSE
    ASM_MESON_TAC[rh_bose_signals];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_weight_shift (k:B ring) (rh_bose_l (TT:(A)rh_bose))
      (\y. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr)
             ((z:idx->idx->(idx->num)->A) y)) w =
    rh_bose_weight_shift k (rh_bose_l TT)
      (\y. rh_signal_map (rh_bose_l TT) (rh_pricing_map pr)
             ((z0:idx->idx->(idx->num)->A) y)) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_bose_weight_shift; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOSE_SUBSTITUTE_SUBST_CONG THEN
    EXISTS_TAC `ixsum (Xs:idx->bool) Ys` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights k (TT:(A)rh_bose))` THEN
      ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_BOSE_SUBSTITUTE_SHIFT_VAR_AT];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_BOSE_SHIFT_COST THEN
  MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[rh_bose_weights] THEN
    MATCH_MP_TAC RH_BOSE_SUBSTITUTE_WEIGHT_SHIFT_IN THEN BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `rh_signal_ring (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (Xs:idx->bool)` THEN
      ASM_SIMP_TAC[RH_SIGNAL_MAP];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_SIGNAL_MAP_APPLY; o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(w:idx->(idx->num)->B) IN ring_carrier (rh_bose_weights k (TT:(A)rh_bose))` THEN
      ASM_REWRITE_TAC[rh_bose_weights]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOSE_SUBSTITUTE_HAS_SHIFT_GEN THEN
    MAP_EVERY EXISTS_TAC [`Xs:idx->bool`; `Ys:idx->bool`] THEN
    ASM_SMT_TAC[rh_bose_weights; rh_bose_signals]]);;
