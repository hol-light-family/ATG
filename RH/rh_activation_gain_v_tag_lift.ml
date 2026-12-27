(* ========================================================================= *)
(* Concatenating virtual programs. A genuine tag certificate is a virtual    *)
(* one (RH_BOSE_VTAG_OF_TAG); a finite family of virtual tags is realized    *)
(* simultaneously along one cheap path (RH_BOSE_VTAG_REALIZE).               *)
(*                                                                           *)
(* Encoding (RH/rh_activation_gain_v_tag.ml, RH/rh_pressure_tag_basic.ml).   *)
(*  - Systems TT:(A)rh_bose over r:A ring (hypothesis rh_bose r TT, and      *)
(*    FINITE (rh_bose_x TT) in RH_BOSE_VTAG_REALIZE); the label signals      *)
(*    z:idx->A take values in the carrier of r on the labels (a hypothesis,  *)
(*    needed to transport rh_signal_c r (rh_bose_l TT) z along embeddings).  *)
(*  - RH_BOSE_VTAG_REALIZE: the finite index set is a FINITE set J of any    *)
(*    type I, with families n, z, req indexed by I; the existential is over  *)
(*    the system UU:(A)rh_bose and the row map e:idx->idx (rows are sets of  *)
(*    idx).                                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_v_tag.ml";;
needs "RH/rh_pressure_tag_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_VTAG_OF_TAG = prove
 (`!(r:A ring) (TT:(A)rh_bose) p n (z:idx->A) (req:pl->bool) g.
        rh_bose r TT /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
        rh_bose_tag r TT p n (rh_signal_c r (rh_bose_l TT) z) g /\ req g
        ==> rh_bose_vtag r TT p n z req`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_bose_vtag] THEN
  ASM_SMT_TAC[RH_BOSE_PATH_RULES; rh_bose_embeds; RH_BOSE_EMBEDS_TAG; RH_SIGNAL_RENAME_C]);;

let RH_BOSE_VTAG_REALIZE = prove
 (`!(r:A ring) (TT:(A)rh_bose) p (J:I->bool) (n:I->num) (z:I->idx->A)
    (req:I->pl->bool) eps.
        rh_bose r TT /\ FINITE (rh_bose_x TT) /\ FINITE J /\
        (!i l. i IN J /\ l IN rh_bose_l TT ==> z i l IN ring_carrier r) /\
        (!i. i IN J ==> rh_bose_vtag r TT p (n i) (z i) (req i)) /\ &0 < eps
        ==> ?UU e. rh_bose_path r TT UU e eps /\
                   !i. i IN J
                       ==> ?g. rh_bose_tag r UU p (n i)
                                 (rh_signal_c r (rh_bose_l UU) (z i)) g /\
                               req i g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s:I->bool. FINITE s
      ==> s SUBSET J
          ==> !eps. &0 < eps
                    ==> ?UU e. rh_bose_path (r:A ring) TT UU e eps /\
                               !i. i IN s
                                   ==> ?g. rh_bose_tag r UU p (n i)
                                             (rh_signal_c r (rh_bose_l UU)
                                                (z i)) g /\
                                           req i g`
   (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_RULES];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `d0:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d0 / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose (r:A ring) UU /\ FINITE (rh_bose_x UU) /\
                rh_bose_embeds r TT UU e /\ rh_bose_l UU = rh_bose_l TT`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_BOSE_PATH_FINITE; RH_BOSE_PATH_EMBEDS;
                  RH_BOSE_PATH_L];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:I` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_bose_vtag"))
        (concl th))) THEN
  ASM_REWRITE_TAC[rh_bose_vtag] THEN
  DISCH_THEN(MP_TAC o SPECL [`UU:(A)rh_bose`; `e:idx->idx`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `d0 / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `g:pl`)) THEN
  MAP_EVERY EXISTS_TAC [`VV:(A)rh_bose`; `(d:idx->idx) o (e:idx->idx)`] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `d0 = d0 / &2 + d0 / &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_PATH_RULES];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[IN_INSERT] THEN
  ASM_CASES_TAC `i:I = x` THEN ASM_SIMP_TAC[RH_BOSE_PATH_L] THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_L]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "rh_bose_tag"))
        (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':pl` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g':pl` THEN
  MP_TAC(ISPECL [`r:A ring`; `UU:(A)rh_bose`; `VV:(A)rh_bose`; `d:idx->idx`;
                 `p:num`; `(n:I->num) i`;
                 `(rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose))
                              ((z:I->idx->A) i):idx->(idx->num)->A)`;
                 `g':pl`] RH_BOSE_EMBEDS_TAG) THEN
  ASM_SMT_TAC[RH_BOSE_PATH_BOSE; RH_SIGNAL_RENAME_C; RH_BOSE_PATH_EMBEDS]);;
