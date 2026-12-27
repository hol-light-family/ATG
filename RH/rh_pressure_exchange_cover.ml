(* ========================================================================= *)
(* From tag coverage to eligible simple masks. Out of the coverage witnesses *)
(* (rh_local_data_tag_cover) over a system where the minus profiles are      *)
(* available, build simple masks eligible for a lowering by n units: high    *)
(* enough to give access to the plus profiles via reads and low enough that  *)
(* lowering makes them free under an existing read.                          *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_exchange_law.ml,                                 *)
(* RH/rh_pressure_exchange_simple_mask.ml, RH/rh_pressure_mask_affine.ml).   *)
(*  - That the simple mask sm is eligible for a lowering by n units is       *)
(*    rh_bose_eligible r TT p z sm n, with four conjuncts: z is read with    *)
(*    rh_pl_zero, the head of sm has a negative intercept, n <= p, and the   *)
(*    profile of sm lies, with a positive gap, below the profile of a tag    *)
(*    certificate of z for n units (rh_bose_tag). Simple masks are           *)
(*    rh_pressure_exchange_simple_mask (variable sm); the PL function 0 is   *)
(*    rh_pl_zero.                                                            *)
(*  - The lowering of sm by n units is rh_local_data_lower p D sm n, the     *)
(*    shift of the mask of sm by minus n times rh_local_data_beta p D.       *)
(*  - In RH_LOCAL_DATA_TAG_COVER_EXISTS_ELIGIBLE the masks are indexed by a  *)
(*    FINITE set s of idx, with a family sm:idx->...simple_mask that is      *)
(*    valid on s (a part of the conclusion); the sup of 0 and g is           *)
(*    rh_pl_sup rh_pl_zero g, and the order of PL functions is rh_pl_le.     *)
(*  - RH_BOSE_ELIGIBLE_LOWER_NEG has the hypotheses prime p and              *)
(*    rh_local_data_valid r k p D.                                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_exchange_law.ml";;
needs "RH/rh_pressure_exchange_simple_mask.ml";;
needs "RH/rh_pressure_mask_affine.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_eligible = new_definition
 `rh_bose_eligible (r:A ring) (TT:(A)rh_bose) (p:num) (z:idx->(idx->num)->A)
                   (sm:rh_pressure_exchange_simple_mask) (n:num) <=>
    rh_bose_read r TT z rh_pl_zero /\
    rh_pair_b (rh_pressure_exchange_simple_mask_head sm) < &0 /\
    n <= p /\
    (?l delta. rh_bose_tag r TT p n z l /\ &0 < delta /\
               !P. rh_pl_fun (rh_pressure_exchange_simple_mask_profile sm) P +
                   delta <= rh_pl_fun l P)`;;

let rh_local_data_lower = new_definition
 `rh_local_data_lower (p:num) (D:(A,B)rh_local_data)
                      (sm:rh_pressure_exchange_simple_mask) (n:num) =
    rh_mask_shift (rh_pressure_exchange_simple_mask_mask sm)
                  (--(&n * rh_local_data_beta p D))`;;

let RH_LOCAL_DATA_LOWER_PROFILE = prove
 (`!p (D:(A,B)rh_local_data) sm n P.
        rh_pressure_exchange_simple_mask_valid sm
        ==> rh_pl_fun (rh_mask_profile (rh_local_data_lower p D sm n)) P =
            rh_pl_fun (rh_pressure_exchange_simple_mask_profile sm) P -
            &n * rh_local_data_beta p D`,
  ASM_SMT_TAC[rh_local_data_lower; rh_pressure_exchange_simple_mask_profile;
    RH_MASK_SHIFT_PROFILE_APPLY; RH_PRESSURE_EXCHANGE_SIMPLE_MASK_MASK_VALID]);;

let RH_LOCAL_DATA_TAG_COVER_EXISTS_ELIGIBLE = prove
 (`!(r:A ring) p (D:(A,B)rh_local_data) TT z f g.
        rh_local_data_tag_cover r p D TT z f g /\
        rh_bose_read r TT z rh_pl_zero /\ rh_pl_fun f (vec 0) < &0
        ==> ?(s:idx->bool) (sm:idx->rh_pressure_exchange_simple_mask) n.
              FINITE s /\
              (!i. i IN s ==> rh_pressure_exchange_simple_mask_valid (sm i)) /\
              (!i. i IN s ==> rh_bose_eligible r TT p z (sm i) (n i)) /\
              (!i. i IN s
                   ==> rh_pl_le
                         (rh_mask_profile (rh_local_data_lower p D (sm i) (n i)))
                         (rh_pl_sup rh_pl_zero g)) /\
              (!P. max (&0) (rh_pl_fun g P) < rh_pl_fun f P
                   ==> ?i. i IN s /\
                           rh_pl_fun f P <=
                           rh_pl_fun (rh_pressure_exchange_simple_mask_profile
                                        (sm i)) P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_local_data_tag_cover] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `q = \a. rh_pl_inf (rh_pl_inf f (rh_pl_sub (l a) (rh_pl_const (delta a))))
              (rh_pl_add (rh_pl_sup rh_pl_zero g)
                 (rh_pl_const (&((n:num->num) a) * rh_local_data_beta p (D:(A,B)rh_local_data))))` THEN
  SUBGOAL_THEN
   `!a P. rh_pl_fun ((q:num->pl) a) P =
          min (min (rh_pl_fun f P) (rh_pl_fun (l a) P - delta a))
              (max (&0) (rh_pl_fun g P) + &((n:num->num) a) * rh_local_data_beta p (D:(A,B)rh_local_data))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_INF_APPLY; RH_PL_SUB_APPLY; RH_PL_ADD_APPLY; RH_PL_SUP_APPLY;
     RH_PL_CONST_APPLY; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. rh_pl_fun ((q:num->pl) a) (vec 0) < &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `a:num` (ISPEC `(q:num->pl) a` RH_PRESSURE_EXCHANGE_SIMPLE_MASK_COVER)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`S:num->idx->bool`;
                       `SM:num->idx->rh_pressure_exchange_simple_mask`] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  EXISTS_TAC `ixsigma (IMAGE Ixn As) (\c. (S:num->idx->bool) (rh_graded_ixnum c))` THEN
  EXISTS_TAC `\c. (SM:num->idx->rh_pressure_exchange_simple_mask)
                    (rh_graded_ixnum (ixfst c)) (ixsnd c)` THEN
  EXISTS_TAC `\c. (n:num->num) (rh_graded_ixnum (ixfst c))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSIGMA; FINITE_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_IN_IXSIGMA; LEFT_IMP_EXISTS_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN CONJ_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM; TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`;
      RH_GRADED_IXNUM_IXN] THEN
    MAP_EVERY X_GEN_TAC [`c:idx`; `a:num`] THEN DISCH_TAC THEN
    X_GEN_TAC `b:idx` THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; RH_GRADED_IXNUM_IXN] THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `a:num`) THEN
    REWRITE_TAC[rh_pl_le] THEN ASM_SMT_TAC[rh_bose_eligible;
      RH_PRESSURE_EXCHANGE_SIMPLE_MASK_PROFILE_ZERO; RH_LOCAL_DATA_LOWER_PROFILE;
      RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY];
    X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:real^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `a:num`) THEN
    DISCH_THEN(MP_TAC o SPEC `P:real^2` o last o CONJUNCTS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ixpair (Ixn a) i` THEN
    REWRITE_TAC[TR_BASIC_IXPAIR; RH_GRADED_IXNUM_IXN] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Ixn a`; `i:idx`] THEN
      ASM_REWRITE_TAC[RH_GRADED_IXNUM_IXN] THEN ASM SET_TAC[];
      ASM_REAL_ARITH_TAC]]);;

let RH_BOSE_ELIGIBLE_LOWER_NEG = prove
 (`!(r:A ring) (k:B ring) TT p z sm n D.
        prime p /\ rh_local_data_valid r k p D /\
        rh_pressure_exchange_simple_mask_valid sm /\
        rh_bose_eligible r TT p z sm n
        ==> rh_pl_fun (rh_mask_profile (rh_local_data_lower p D sm n)) (vec 0) <
            &0`,
  ASM_SMT_TAC[rh_bose_eligible; RH_LOCAL_DATA_LOWER_PROFILE;
    RH_PRESSURE_EXCHANGE_SIMPLE_MASK_PROFILE_ZERO; RH_LOCAL_DATA_BETA_POS; REAL_LE_MUL]);;
