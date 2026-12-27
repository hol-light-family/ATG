(* ========================================================================= *)
(* The selection of a family of auxiliary bands that meets the requirements  *)
(* of the neutral substitution simultaneously (small fee of the test star, a *)
(* cooling plan), and the summation step BEAL_NS_BALANCE, an inequality      *)
(* between finite sums of real numbers.                                      *)
(*                                                                           *)
(*   BEAL_NS_SELECTION             the selection                             *)
(*   beal_ns_charge n S H C        the error factor of the summation step,   *)
(*                                 with the cooling expense coefficient C    *)
(*   BEAL_NS_CHARGE_POS            the charge is positive                    *)
(*   BEAL_NS_BALANCE               the summation step                        *)
(*                                                                           *)
(* Encoding (see Beal/beal_neutral_substitution_star.ml, _cooling.ml,        *)
(* _auxiliary.ml for the data of BEAL_NS_SELECTION).                         *)
(* - BEAL_NS_SELECTION: the field is inside the complex numbers (it has an   *)
(*   input s); A:beal_env has a finite nonempty carrier; J is a finite set   *)
(*   (FINITE J); the conclusion has the conjunct &0 <= d; the existence of a *)
(*   plan is ?r. beal_ns_plan .. r; the number m of the auxiliary family     *)
(*   (beal_ns_aux k s ph S d p m a) is quantified together with a.           *)
(* - beal_ns_charge and BEAL_NS_BALANCE: the index type is the type variable *)
(*   I, with S, H, V finite sets of it.                                      *)
(* - BEAL_NS_BALANCE: the hypotheses on n and r (for v), on the sums of      *)
(*   n v * r v (for W) and on the v outside S and H are asked only for       *)
(*   v IN V and W SUBSET V. This is what the proof uses (v IN V and          *)
(*   W = V DIFF (S UNION H)), and BEAL_NS_RULE of                            *)
(*   Beal/beal_neutral_substitution.ml has them at the finite places only:   *)
(*   the index type there is complex->bool, of which the finite places are a *)
(*   subset.                                                                 *)
(* - BEAL_NS_CHARGE_POS: likewise n is asked to be nonnegative on S and H    *)
(*   only.                                                                   *)
(* Inputs: Beal/beal_neutral_substitution_cooling.ml (beal_ns_plan,          *)
(* BEAL_NS_COOLING_PLAN), Beal/beal_neutral_substitution_star.ml             *)
(* (beal_ns_signals_star, BEAL_NS_SIGNALS_STAR_FEE; with it                  *)
(* Beal/beal_neutral_substitution_auxiliary.ml: BEAL_NS_AUXILIARY, and       *)
(* Beal/beal_neutral_substitution_syntax.ml).                                *)
(* The proofs use SUM_LE, SUM_ADD, SUM_RMUL, SUM_UNION (BEAL_NS_BALANCE),    *)
(* SUM_POS_LE (BEAL_NS_CHARGE_POS) and EVENTUALLY_WITHINREAL for the net     *)
(* atreal .. within .. (BEAL_NS_SELECTION).                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_cooling.ml";;
needs "Beal/beal_neutral_substitution_star.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The selection: the choice of a family of bands can accommodate a number   *)
(* of requirements simultaneously                                            *)
let BEAL_NS_SELECTION = prove
 (`!k emb s ph S A J Y kappa dl G.
          beal_spectral_field k /\ beal_spectral_input k emb s /\
          (!v. v IN tr_arith_fin_place k
               ==> ph v IN
                   group_carrier(galois_group (subfield_generated k {},k) I)) /\
          FINITE S /\ S SUBSET tr_arith_fin_place k /\
          FINITE (beal_cone_env_carrier A) /\
          ~(beal_cone_env_carrier A = {}) /\
          FINITE J /\ beal_ns_signals k A J Y /\
          (!v. v IN tr_arith_fin_place k /\ ~(v IN S)
               ==> beal_spectral_flag_w (beal_spectral_input_flag s v) = &0) /\
          &0 < kappa /\ &0 < dl /\
          FINITE {v | v IN tr_arith_fin_place k /\ ~G v}
          ==> eventually
               (\d. &0 <= d /\
                    ?C. &0 < C /\
                        !e. &0 < e
                            ==> !R. ?p. prime p /\ R <= log(&p) /\
                                        ?(m:num) a.
                                          beal_ns_aux k s ph S d p m a /\
                                          kappa *
                                          beal_wp_test_fee k A
                                            (beal_ns_signals_star
                                               k A J Y a d m kappa) <= e /\
                                          ?r. beal_ns_plan k
                                                (beal_spectral_input_band s)
                                                dl G m (beal_ns_aux_d a)
                                                (C * log(&p)) r)
               (atreal (beal_band_width (beal_spectral_input_band s)) within
                {d | d < beal_band_width (beal_spectral_input_band s)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `beal_spectral_input_band s`; `dl:real`;
    `G:(complex->bool)->bool`] BEAL_NS_COOLING_PLAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `B1:real` (LABEL_TAC "plan")))) THEN
  MP_TAC(SPEC_ALL BEAL_NS_AUXILIARY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = beal_band_width (beal_spectral_input_band s)` THEN
  SUBGOAL_THEN `&0 < W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[BEAL_BAND_WIDTH_POS]; ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "aux"))) THEN
  EXISTS_TAC `min dd W` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "aux" (MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` (X_CHOOSE_THEN `C1:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aux")))) THEN
  EXISTS_TAC `c1 * C1:real` THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN X_GEN_TAC `R:real` THEN
  REMOVE_THEN "aux" (MP_TAC o SPEC `R:real`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "aux"))))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `m:num` THEN
  MP_TAC(SPEC_ALL BEAL_NS_SIGNALS_STAR_FEE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (LABEL_TAC "fee")) THEN
  REMOVE_THEN "aux" (MP_TAC o SPEC `max B1 B2`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:beal_ns_aux` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "fee" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "plan" (MP_TAC o SPECL [`m:num`; `beal_ns_aux_d a`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:(complex->bool)->real` THEN
  REWRITE_TAC[beal_ns_plan] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `V:(complex->bool)->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `&m * c1:real` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&m * c1 <= (C1 * log(&p)) * c1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REAL_ARITH_TAC]);;

(* The charge: the error factor including the cooling expense coefficient C *)
let beal_ns_charge = new_definition
 `beal_ns_charge (n:I->real) (S:I->bool) (H:I->bool) (C:real) =
    &2 + sum S n + sum H n + C`;;

let BEAL_NS_CHARGE_POS = prove
 (`!(n:I->real) S H C.
        FINITE S /\ FINITE H /\
        (!v. v IN S ==> &0 <= n v) /\ (!v. v IN H ==> &0 <= n v) /\ &0 <= C
        ==> &0 < beal_ns_charge n S H C`,
  ASM_SMT_TAC[beal_ns_charge; SUM_POS_LE]);;

(* The summation step in neutral substitution. c is cold cost, w thermal     *)
(* cost; unadorned letters refer to the auxiliary test; the suffix 0 to the  *)
(* neutral taps; cdisc to discounted taps; wf to flagged taps. Cooling       *)
(* scales r may be zero off the denominators.                                *)
let BEAL_NS_BALANCE = prove
 (`!(n:I->real) S H V c c0 cdisc fee C L e w wf w0 r.
        FINITE V /\ DISJOINT S H /\ S SUBSET V /\ H SUBSET V /\
        (!v. v IN V ==> &0 <= n v) /\
        &0 < e /\ &1 <= L /\
        (c0 - c) * L <= e /\
        sum V (\v. n v * (c - w v)) <= cdisc - c + fee + e /\
        (!v. v IN S ==> w v <= wf v) /\
        (!v. v IN H ==> w v <= w0 v) /\
        (!v. v IN V ==> &0 <= r v) /\
        (!W. W SUBSET V ==> sum W (\v. n v * r v) <= C * L) /\
        (!v. v IN V /\ ~(v IN S) /\ ~(v IN H)
             ==> w v <= r v * c0 + (&1 - r v) * c)
        ==> sum S (\v. n v * (c0 - wf v)) + sum H (\v. n v * (c0 - w0 v)) <=
            cdisc - c0 + fee + e * beal_ns_charge n S H C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c0 - c <= e / L /\ &0 <= e / L` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `c0 - c <= e` ASSUME_TAC THENL
   [SUBGOAL_THEN `e / L <= e` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= e * (L - &1) ==> e <= e * L`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(A:I->bool) f.
        A SUBSET V /\ (!v. v IN A ==> w v <= f v)
        ==> sum A (\v. n v * (c0 - f v)) <=
            sum A (\v. n v * (c - w v)) + sum A n * e`
  (LABEL_TAC "inside") THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUM_RMUL; SUM_ADD; SUM_LE; REAL_ADD_LDISTRIB;
     REAL_LE_LMUL];
    ALL_TAC] THEN
  ABBREV_TAC `W = (V:I->bool) DIFF (S UNION H)` THEN
  SUBGOAL_THEN
   `FINITE(S:I->bool) /\ FINITE(H:I->bool) /\ FINITE(W:I->bool) /\
    W SUBSET V`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBSET_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(sum W (\v:I. n v * (c - w v))) <= C * e` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum W (\v:I. n v * r v) * e / L` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_NEG; GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:I` THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[IN_DIFF; IN_UNION; DE_MORGAN_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_RNEG; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(r:I->real) v * (c0 - c) <= r v * e / L` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      TRANS_TAC REAL_LE_TRANS `(C * L) * e / L` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < L` THEN
        CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum V (\v:I. n v * (c - w v)) =
    sum W (\v. n v * (c - w v)) +
    sum S (\v. n v * (c - w v)) + sum H (\v. n v * (c - w v))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(V:I->bool) = W UNION (S UNION H)` SUBST1_TAC THENL
     [EXPAND_TAC "W" THEN ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION] THEN EXPAND_TAC "W" THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SUM_UNION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_ns_charge]);;

type_invention_error := false;;
