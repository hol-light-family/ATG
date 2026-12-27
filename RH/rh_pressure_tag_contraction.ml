(* ========================================================================= *)
(* Contracting a graded degree (RH_GRADED_LAWS_CONTRACT). If the view is     *)
(* retained on the remaining degrees, a degree can be summed out provided    *)
(* its score covers the diagonal multiplier (diagonal law, then the          *)
(* indicator kernel law).                                                    *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml).                                  *)
(*  - The degrees of a correspond to the pairs (e, i) with e a degree of b   *)
(*    and i of type B: r is a function from degrees to pairs with an         *)
(*    explicit inverse rs, inverse to each other between the degrees of a    *)
(*    and these pairs; only the additivity of the first component is         *)
(*    assumed (all the proof uses), so B needs no structure.                 *)
(*  - The sums over B are stated as: finite support and ring_sum over (:B).  *)
(*  - That the view is retained is the implication of the degree             *)
(*    relations; the purity of u on the degree view is purity of             *)
(*    u o (rh_graded_decode a); the arrays have the same label set; the      *)
(*    logarithm of the nonzero absolute value is log.                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
needs "Tensor/rh_price_view_pure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_LAWS_CONTRACT = prove
 (`!(k:A ring) v P a b
    (r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) rs u.
        rh_plane_price k v P /\ rh_graded_laws k v P /\
        rh_graded k a /\ rh_graded k b /\ rh_graded_l b = rh_graded_l a /\
        (!d. d IN rh_graded_degrees a
             ==> FST (r d) IN rh_graded_degrees b /\ rs (r d) = d) /\
        (!e i. e IN rh_graded_degrees b
               ==> rs (e,i) IN rh_graded_degrees a /\ r (rs (e,i)) = (e,i)) /\
        (!d d'. d IN rh_graded_degrees a /\ d' IN rh_graded_degrees a
                ==> FST (r (rh_graded_deg_add d d')) =
                    rh_graded_deg_add (FST (r d)) (FST (r d'))) /\
        rh_view_pure k (rh_graded_degree_view a) (\c. u (rh_graded_decode a c)) /\
        rh_view_le (rh_view_center (rh_graded_label b))
                   (rh_view_center (rh_graded_label a)) /\
        (!s d d'. d IN rh_graded_degrees a /\ d' IN rh_graded_degrees a /\
                  rh_graded_deg_rel a s d d'
                  ==> rh_graded_deg_rel b s (FST (r d)) (FST (r d'))) /\
        (!l e. l IN rh_graded_l b /\ e IN rh_graded_degrees b
               ==> FINITE {i | ~(ring_mul k (rh_graded_coeff a l (rs (e,i)))
                                           (u (rs (e,i))) = ring_0 k)} /\
                   rh_graded_coeff b l e =
                   ring_sum k (:B)
                     (\i. ring_mul k (rh_graded_coeff a l (rs (e,i)))
                                     (u (rs (e,i))))) /\
        (!e i. e IN rh_graded_degrees b /\ ~(u (rs (e,i)) = ring_0 k)
               ==> rh_graded_score b e + log (v (u (rs (e,i)))) <=
                   rh_graded_score a (rs (e,i)))
        ==> lib_ereal_le (rh_graded_pressure k b P) (rh_graded_pressure k a P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (rh_graded_l (a:(A)rh_graded)) /\ FINITE (rh_graded_x a) /\
    FINITE (rh_graded_i a) /\ FINITE (rh_graded_x (b:(A)rh_graded)) /\
    FINITE (rh_graded_i b)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_graded]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN rh_graded_degrees (a:(A)rh_graded) ==> (u:(idx->num)#(idx->num)->A) d IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:(idx->num)#(idx->num)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rh_graded_degree_view (a:(A)rh_graded)`;
                   `\c. (u:(idx->num)#(idx->num)->A) (rh_graded_decode (a:(A)rh_graded) c)`;
                   `rh_graded_code (a:(A)rh_graded) d`] RH_VIEW_PURE_IN_CARRIER_LEMMA) THEN
    ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; FUN_IN_IMAGE] THEN
    ASM_SMT_TAC[rh_graded_decode; rh_graded_code; rh_graded_degrees; RH_GRADED_DEG_CODE];
    ALL_TAC] THEN
  ABBREV_TAC
   `a' = RhGraded (rh_graded_label (a:(A)rh_graded)) (rh_graded_x a) (rh_graded_row a)
           (rh_graded_i a) (rh_graded_tap a)
           (\d. rh_graded_score (b:(A)rh_graded)
                  (FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d)))
           (\l d. ring_mul (k:A ring) (rh_graded_coeff a l d)
                    ((u:(idx->num)#(idx->num)->A) d))` THEN
  SUBGOAL_THEN
   `rh_graded_label (a':(A)rh_graded) = rh_graded_label a /\
    rh_graded_x a' = rh_graded_x a /\ rh_graded_row a' = rh_graded_row a /\
    rh_graded_i a' = rh_graded_i a /\ rh_graded_tap a' = rh_graded_tap a /\
    rh_graded_score a' = (\d. rh_graded_score (b:(A)rh_graded)
                  (FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d))) /\
    rh_graded_coeff a' = (\l d. ring_mul (k:A ring) (rh_graded_coeff a l d)
                    ((u:(idx->num)#(idx->num)->A) d))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a'" THEN REWRITE_TAC[rh_graded_label; rh_graded_x; rh_graded_row;
      rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_coeff];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_l (a':(A)rh_graded) = rh_graded_l (a:(A)rh_graded) /\
                rh_graded_degrees a' = rh_graded_degrees a /\
                rh_graded_degree_view a' = rh_graded_degree_view a /\
                (!s d e. rh_graded_deg_rel a' s d e <=> rh_graded_deg_rel a s d e) /\
                (!c. rh_graded_decode a' c = rh_graded_decode a c)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_l; rh_graded_degrees; rh_graded_degree_view;
                    rh_graded_deg_rel; rh_graded_decode];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l d. l IN rh_graded_l (a:(A)rh_graded) /\ d IN rh_graded_degrees a
           ==> rh_graded_coeff a l d IN ring_carrier (k:A ring)) /\
    (!d e. d IN rh_graded_degrees (b:(A)rh_graded) /\ e IN rh_graded_degrees b
           ==> rh_graded_score b (rh_graded_deg_add d e) =
               rh_graded_score b d + rh_graded_score b e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded (k:A ring) (a':(A)rh_graded)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lib_ereal_le (rh_graded_pressure (k:A ring) (a':(A)rh_graded) P)
                 (rh_graded_pressure k a P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`a:(A)rh_graded`; `a':(A)rh_graded`;
       `\d:(idx->num)#(idx->num). d`; `u:(idx->num)#(idx->num)->A`; `&0`] o
       MATCH_MP RH_BOSE_MONO_DIAGONAL_FIELD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RH_VIEW_LE_REFL; BIJ; INJ; SURJ];
      MP_TAC(ISPEC `rh_graded_pressure (k:A ring) a P` LIB_EREAL_CASES) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; REAL_ADD_RID]];
    ALL_TAC] THEN
  (TRANS_TAC LIB_EREAL_LE_TRANS `rh_graded_pressure (k:A ring) (a':(A)rh_graded) P` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a':(A)rh_graded`; `b:(A)rh_graded`; `{}:A->bool`;
     `\(l:idx) (d:(idx->num)#(idx->num)) (e:(idx->num)#(idx->num)).
         if FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d) = e
         then ring_1 (k:A ring) else ring_0 k`; `&0`] o
     MATCH_MP RH_BOSE_MONO_KERNEL_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `!l d e. l IN rh_graded_l (a:(A)rh_graded) /\ d IN rh_graded_degrees a
              ==> ring_mul (k:A ring) (ring_mul k (rh_graded_coeff a l d)
                                   ((u:(idx->num)#(idx->num)->A) d))
                    (if FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d) = e
                     then ring_1 k else ring_0 k) =
                  if FST (r d) = e then ring_mul k (rh_graded_coeff a l d) (u d)
                  else ring_0 k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_MUL];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ALL_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l:idx`; `e:(idx->num)#(idx->num)`] o check (fun th ->
        can (find_term (fun t -> is_const t && fst(dest_const t) = "FINITE")) (concl th) &&
        is_forall (concl th))) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\i:B. (rs:((idx->num)#(idx->num))#B->(idx->num)#(idx->num)) (e,i))
          {i | ~(ring_mul (k:A ring) (rh_graded_coeff (a:(A)rh_graded) l (rs (e,i)))
                   ((u:(idx->num)#(idx->num)->A) (rs (e,i))) = ring_0 k)}` THEN
      ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE];
      ALL_TAC;
      ASM_SMT_TAC[]];
    MP_TAC(ISPEC `rh_graded_pressure (k:A ring) a' P` LIB_EREAL_CASES) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[lib_ereal_add; REAL_ADD_RID]]) THENL
  [(SUBGOAL_THEN
   `(!d. d IN rh_graded_degrees (a:(A)rh_graded)
         ==> rh_graded_decode a (rh_graded_code a d) = d) /\
    (!e. e IN rh_graded_degrees (b:(A)rh_graded)
         ==> rh_graded_decode b (rh_graded_code b e) = e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_graded_decode; rh_graded_code; rh_graded_degrees; RH_GRADED_DEG_CODE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) {}`;
    `rh_view_prod (rh_view_center (rh_graded_label (a:(A)rh_graded)))
       (rh_view_prod (rh_graded_degree_view a) (rh_graded_degree_view (b:(A)rh_graded)))`;
    `rh_graded_degree_view (b:(A)rh_graded)`;
    `\z. rh_graded_code (b:(A)rh_graded)
           (FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B)
                   (rh_graded_decode (a:(A)rh_graded) (ixfst (ixsnd z)))))`;
    `\z:idx. ixsnd (ixsnd z)`] RH_VIEW_PURE_EQ) THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_SEPARATES; rh_view_le; RH_VIEW_REL_COMAP] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:real^2`; `z:idx`; `z':idx`] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_VIEW_REL_IN) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rh_view_rel
      (rh_view_prod (rh_view_center (rh_graded_label (a:(A)rh_graded)))
       (rh_view_prod (rh_graded_degree_view a) (rh_graded_degree_view (b:(A)rh_graded))))
      s z z'` THEN
    REWRITE_TAC[RH_VIEW_REL_PROD] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?d d'. d IN rh_graded_degrees (a:(A)rh_graded) /\ d' IN rh_graded_degrees a /\
             ixfst (ixsnd z) = rh_graded_code a d /\ ixfst (ixsnd z') = rh_graded_code a d'`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t -> MP_TAC(CONJUNCT1(MATCH_MP TR_BASIC_IXPROD_FST_SND (ASSUME t))))
       [`ixsnd z IN ixprod (rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded)))
                     (rh_view_carrier (rh_graded_degree_view (b:(A)rh_graded)))`;
        `ixsnd z' IN ixprod (rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded)))
                     (rh_view_carrier (rh_graded_degree_view (b:(A)rh_graded)))`] THEN
      ASM_SIMP_TAC[RH_GRADED_DEGREE_VIEW_REL; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_REL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_VIEW_PURE_CONGR) th)) THEN
  X_GEN_TAC `z:idx` THEN REWRITE_TAC[RH_VIEW_REL_PROD] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o check (can (term_match []
    `ixsnd (z:idx) IN X`) o concl)) THEN
  SUBGOAL_THEN
   `?d e. d IN rh_graded_degrees (a:(A)rh_graded) /\ e IN rh_graded_degrees (b:(A)rh_graded) /\
          ixfst (ixsnd z) = rh_graded_code a d /\ ixsnd (ixsnd z) = rh_graded_code b e`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`ixfst (ixsnd z) IN rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded))`;
      `ixsnd (ixsnd z) IN rh_view_carrier (rh_graded_degree_view (b:(A)rh_graded))`] THEN
    SUBGOAL_THEN
     `rh_view_carrier (rh_graded_degree_view (a:(A)rh_graded)) =
      IMAGE (rh_graded_code a) (rh_graded_degrees a) /\
      rh_view_carrier (rh_graded_degree_view (b:(A)rh_graded)) =
      IMAGE (rh_graded_code b) (rh_graded_degrees b)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_REL]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `rh_graded_decode (b:(A)rh_graded)`) THEN
  ASM_SIMP_TAC[]);
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) (rh_graded_degrees (a:(A)rh_graded))
      (\d. if FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d) = e
           then ring_mul k (rh_graded_coeff a l d) ((u:(idx->num)#(idx->num)->A) d)
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{d | d IN rh_graded_degrees (a:(A)rh_graded) /\
         FST ((r:(idx->num)#(idx->num)->((idx->num)#(idx->num))#B) d) = e} =
    IMAGE (\i:B. (rs:((idx->num)#(idx->num))#B->(idx->num)#(idx->num)) (e,i)) (:B)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:idx`; `e:(idx->num)#(idx->num)`] o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "FINITE")) (concl th) &&
    is_forall (concl th))) THEN
  ASM_SIMP_TAC[])]);;
