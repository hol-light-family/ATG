(* ========================================================================= *)
(* Perturbing a sensor to allow localized shifts of its profile: the same    *)
(* small bend is added to both branches of a sensor; the resulting profile   *)
(* has independent parameters (knobs), each affecting it on a short          *)
(* interval of the logarithmic scale.                                        *)
(*                                                                           *)
(* Encoding. Tents are those of RH/rh_activation_sensor_tent.ml, windows     *)
(* those of RH/rh_activation_gain_window.ml and bends those of               *)
(* RH/rh_activation_gain_bend.ml (index type idx).                           *)
(*  - A perturbation of the tent t is the data ix, center, tent, region with *)
(*    the predicate                                                          *)
(*      rh_activation_gain_perturb t d u peak rho eps ix center tent region  *)
(*    where ix is a finite nonempty set of idx (so that the knob sets of a   *)
(*    family of perturbations can be put together with ixsigma and ixpair),  *)
(*    center and the knob vectors theta are functions on idx (relevant on    *)
(*    ix), tent maps knob vectors to tents and region is a set of knob       *)
(*    vectors.                                                               *)
(*  - That region is a neighbourhood of 0 is: for some e > 0 every theta     *)
(*    with abs(theta i) < e for all i IN ix is in region.                    *)
(*  - The predicate asks rh_activation_tent (tent theta) for every theta     *)
(*    (the proof of RH_ACTIVATION_GAIN_PERTURB takes t itself off the        *)
(*    region).                                                               *)
(*  - The order theta <= phi and the shift condition are pointwise on ix.    *)
(*                                                                           *)
(* RH_ACTIVATION_GAIN_PERTURB assumes rh_activation_tent t and returns the   *)
(* data with an existential. RH_ACTIVATION_GAIN_PERTURB_REALIZE is an        *)
(* internal lemma: the lifted tent, with index sets ixprod of the head       *)
(* indices and the bend indices, and ixprod of the optional side indices     *)
(* and the bend indices without the pair of ixnone and the main piece. The   *)
(* variable phi of the statements is ph in the proofs (phi is the HOL        *)
(* constant of Euler).                                                       *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_gain_window.ml";;
needs "RH/rh_activation_gain_bend.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The predicate of a perturbation.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_activation_gain_perturb = new_definition
 `rh_activation_gain_perturb (t:rh_activation_tent) (d:real) (u:real)
      (peak:real) (rho:real) (eps:real) (ix:idx->bool) (center:idx->real)
      (tent:(idx->real)->rh_activation_tent) (region:(idx->real)->bool) <=>
        FINITE ix /\ ~(ix = {}) /\
        (!i. i IN ix ==> center i IN real_interval[d,u]) /\
        (!theta. rh_activation_tent (tent theta)) /\
        (?e. &0 < e /\
             !theta. (!i. i IN ix ==> abs(theta i) < e) ==> theta IN region) /\
        (!theta s. theta IN region /\ &0 < rh_activation_tent_w t s
                   ==> rh_activation_tent_w t s <=
                       rh_activation_tent_w (tent theta) s) /\
        (!theta. theta IN region
                 ==> rh_activation_tent_valid_cut (tent theta) d) /\
        (!theta s. theta IN region
                   ==> rh_activation_tent_w (tent theta) s <= peak) /\
        (!theta phi s.
            theta IN region /\ phi IN region
            ==> ?i. i IN ix /\
                    rh_activation_tent_w (tent theta) s -
                    rh_activation_tent_w (tent phi) s <= theta i - phi i /\
                    (&0 < rh_activation_tent_w (tent theta) s
                     ==> s IN real_interval[d,u] /\
                         abs(log s - log(center i)) <= rho /\
                         rh_activation_tent_w (tent theta) s <=
                         rh_activation_tent_w t s + eps))`;;

(* ------------------------------------------------------------------------- *)
(* The profile of the tent lowered by r is the profile at the knobs shifted  *)
(* down by r; the profile is monotone in the knobs.                          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_PERTURB_SHIFT = prove
 (`!t d u peak rho eps ix center tent region theta phi r s.
        rh_activation_gain_perturb t d u peak rho eps ix center tent region /\
        theta IN region /\ phi IN region /\ &0 <= r /\
        (!i. i IN ix ==> phi i = theta i - r)
        ==> rh_activation_tent_w (rh_activation_tent_lower (tent theta) r) s =
            rh_activation_tent_w (tent phi) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_gain_perturb] THEN
  ASM_SMT_TAC[RH_ACTIVATION_TENT_W_LOWER]);;

let RH_ACTIVATION_GAIN_PERTURB_MONO = prove
 (`!t d u peak rho eps ix center tent region theta phi s.
        rh_activation_gain_perturb t d u peak rho eps ix center tent region /\
        theta IN region /\ phi IN region /\
        (!i. i IN ix ==> theta i <= phi i)
        ==> rh_activation_tent_w (tent theta) s <=
            rh_activation_tent_w (tent phi) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_gain_perturb] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The existence of a perturbation: all knob perturbations at once.          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_PERTURB_REALIZE = prove
 (`!t (b:(idx)rh_activation_gain_bend) d u rho eta_r theta t'.
        rh_activation_tent t /\ rh_activation_gain_bend b /\
        rh_activation_gain_bend_valid b d u rho eta_r theta /\
        (!i. i IN rh_activation_tent_i t
             ==> SND(rh_activation_tent_head t i) + eta_r <= &0) /\
        (!oj. oj IN ixoption(rh_activation_tent_j t)
              ==> FST(rh_activation_tent_branch t oj) + eta_r <= &0) /\
        rh_activation_tent_i t' =
        ixprod (rh_activation_tent_i t) (rh_activation_gain_bend_i b) /\
        rh_activation_tent_j t' =
        ixprod (ixoption (rh_activation_tent_j t)) (rh_activation_gain_bend_i b)
        DELETE ixpair ixnone (rh_activation_gain_bend_main b) /\
        (!p. rh_activation_tent_head t' p =
             (FST(rh_activation_tent_head t (ixfst p)) +
              rh_activation_gain_bend_slope b (ixsnd p),
              SND(rh_activation_tent_head t (ixfst p)) +
              (rh_activation_gain_bend_intercept b (ixsnd p) +
               theta (ixsnd p)))) /\
        rh_activation_tent_row t' =
        (FST(rh_activation_tent_row t) +
         rh_activation_gain_bend_slope b (rh_activation_gain_bend_main b),
         SND(rh_activation_tent_row t) +
         (rh_activation_gain_bend_intercept b (rh_activation_gain_bend_main b) +
          theta (rh_activation_gain_bend_main b))) /\
        (!p. rh_activation_tent_side t' p =
             (FST(rh_activation_tent_branch t (ixfst p)) +
              rh_activation_gain_bend_slope b (ixsnd p),
              SND(rh_activation_tent_branch t (ixfst p)) +
              (rh_activation_gain_bend_intercept b (ixsnd p) +
               theta (ixsnd p))))
        ==> rh_activation_tent t' /\
            !s. rh_activation_tent_f t' s =
                rh_activation_tent_f t s +
                rh_activation_gain_bend_value b theta s /\
                rh_activation_tent_g t' s =
                rh_activation_tent_g t s +
                rh_activation_gain_bend_value b theta s /\
                rh_activation_tent_w t' s =
                rh_activation_tent_w t s +
                rh_activation_gain_bend_value b theta s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l k s. rh_activation_line_eval
              (FST l + rh_activation_gain_bend_slope b k,
               SND l + (rh_activation_gain_bend_intercept
                          (b:(idx)rh_activation_gain_bend) k + theta k)) s =
            rh_activation_line_eval l s +
            rh_activation_gain_bend_piece b theta k s`
  ASSUME_TAC THENL
   [REWRITE_TAC[rh_activation_line_eval; rh_activation_gain_bend_piece] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th]))
   [rh_activation_gain_bend; rh_activation_tent; rh_activation_gain_bend_valid] THEN
  SUBGOAL_THEN `FST(rh_activation_tent_row t) + eta_r <= &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[ixoption; RH_ACTIVATION_TENT_BRANCH];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_activation_tent t'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_activation_tent] THEN
    REWRITE_TAC[IN_DELETE; IMP_CONJ; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                TR_BASIC_IXPROD_EQ_EMPTY] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD];
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[FINITE_DELETE; TR_BASIC_FINITE_IXPROD;
                   TR_BASIC_FINITE_IXOPTION];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_ADD THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(REAL_ARITH `s < eta_r /\ a + eta_r <= &0 ==> a + s < &0`) THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[ixoption; IN_IMAGE; RH_ACTIVATION_TENT_BRANCH]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN X_GEN_TAC `s:real` THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  SUBGOAL_THEN
   `(?i0. i0 IN rh_activation_tent_i t /\
          rh_activation_line_eval (rh_activation_tent_head t i0) s =
          rh_activation_tent_f t s) /\
    (?oj0. oj0 IN ixoption (rh_activation_tent_j t) /\
           rh_activation_line_eval (rh_activation_tent_branch t oj0) s =
           rh_activation_tent_g t s) /\
    (?k0. k0 IN rh_activation_gain_bend_i b /\
          rh_activation_gain_bend_piece (b:(idx)rh_activation_gain_bend)
            theta k0 s =
          rh_activation_gain_bend_value b theta s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent_f; RH_ACTIVATION_SUP_IMAGE; rh_activation_tent_g;
     RH_ACTIVATION_TENT_FIN; RH_ACTIVATION_GAIN_BEND_EXISTS_ACTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN rh_activation_tent_i t /\
          y IN rh_activation_gain_bend_i (b:(idx)rh_activation_gain_bend)
          ==> rh_activation_line_eval (rh_activation_tent_head t x) s +
              rh_activation_gain_bend_piece b theta y s <=
              rh_activation_tent_f t s + rh_activation_gain_bend_value b theta s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_TENT_HEAD_LE;
     RH_ACTIVATION_GAIN_BEND_PIECE_LE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ixnone IN ixoption (rh_activation_tent_j t)` ASSUME_TAC THENL
   [REWRITE_TAC[ixoption; IN_INSERT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= y /\ y <= x ==> x = y`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_ACTIVATION_TENT_F_LE; TR_BASIC_FORALL_IN_IXPROD;
                   TR_BASIC_IXPAIR];
      MP_TAC(ISPECL [`t':rh_activation_tent`; `s:real`; `ixpair i0 k0`]
        RH_ACTIVATION_TENT_HEAD_LE) THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR]];
    MATCH_MP_TAC(REAL_ARITH `x <= y /\ y <= x ==> x = y`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_ACTIVATION_TENT_G_LE; rh_activation_tent_g; IN_DELETE; IMP_CONJ;
        TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RH_ACTIVATION_TENT_BRANCH; RH_ACTIVATION_GAIN_BEND_PIECE_LE_VALUE;
        RH_ACTIVATION_SUP_IMAGE; RH_ACTIVATION_TENT_FIN];
      ASM_CASES_TAC `oj0 = ixnone /\
                     k0 = rh_activation_gain_bend_main
                            (b:(idx)rh_activation_gain_bend)` THENL
       [ASM_SMT_TAC[RH_ACTIVATION_TENT_BRANCH; RH_ACTIVATION_TENT_ROW_LE];
        MP_TAC(ISPECL [`t':rh_activation_tent`; `s:real`; `ixpair oj0 k0`]
          RH_ACTIVATION_TENT_SIDE_LE) THEN
        ASM_SIMP_TAC[IN_DELETE; TR_BASIC_IXPAIR_IN_IXPROD;
                        TR_BASIC_IXPAIR]]];
    ASM_SMT_TAC[rh_activation_tent_w]]);;

let RH_ACTIVATION_GAIN_PERTURB = prove
 (`!t d u peak rho eps.
        rh_activation_tent t /\ &0 < peak /\ &0 < rho /\ &0 < eps /\
        rh_activation_tent_window t d u peak
        ==> ?ix center tent region.
              rh_activation_gain_perturb t d u peak rho eps ix center tent
                                         region`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_activation_tent_window]
    (ASSUME `rh_activation_tent_window t d u peak`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_activation_tent]
    (ASSUME `rh_activation_tent t`)) THEN
  MP_TAC(ISPECL [`rh_activation_tent_w t`; `real_interval[d,u]`]
    REAL_CONTINUOUS_ATTAINS_SUP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_COMPACT_INTERVAL; REAL_INTERVAL_EQ_EMPTY;
     REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; REAL_CONTINUOUS_ATREAL_WITHINREAL;
     RH_ACTIVATION_TENT_CONTINUOUS_W];
    DISCH_THEN(X_CHOOSE_THEN `s0:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `m1 = sup (IMAGE (\i. SND(rh_activation_tent_head t i))
                              (rh_activation_tent_i t))` THEN
  ABBREV_TAC `m2 = sup (IMAGE (\oj. FST(rh_activation_tent_branch t oj))
                              (ixoption (rh_activation_tent_j t)))` THEN
  SUBGOAL_THEN
   `m1 < &0 /\ (!i. i IN rh_activation_tent_i t
                    ==> SND(rh_activation_tent_head t i) <= m1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SUP_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m2 < &0 /\ (!oj. oj IN ixoption (rh_activation_tent_j t)
                     ==> FST(rh_activation_tent_branch t oj) <= m2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\oj. FST(rh_activation_tent_branch t oj)`;
                   `ixoption (rh_activation_tent_j t)`]
      RH_ACTIVATION_SUP_IMAGE) THEN
    ASM_SIMP_TAC[RH_ACTIVATION_TENT_FIN; RH_ACTIVATION_TENT_FORALL_OPTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?eta_r. &0 < eta_r /\ m1 + eta_r <= &0 /\ m2 + eta_r <= &0 /\
          eta_r * (u + &1) <= eps /\
          eta_r * (u + &1) <= --(rh_activation_tent_f t d) /\
          eta_r * (u + &1) <= --(rh_activation_tent_g t u) /\
          eta_r * (u + &1) <= peak - rh_activation_tent_w t s0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < u + &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `rh_activation_tent_w t s0 < peak` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN
     `&0 < eps / (u + &1) /\
      &0 < --(rh_activation_tent_f t d) / (u + &1) /\
      &0 < --(rh_activation_tent_g t u) / (u + &1) /\
      &0 < (peak - rh_activation_tent_w t s0) / (u + &1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `min (min (--m1) (--m2))
          (min (eps / (u + &1))
               (min (--(rh_activation_tent_f t d) / (u + &1))
                    (min (--(rh_activation_tent_g t u) / (u + &1))
                         ((peak - rh_activation_tent_w t s0) / (u + &1)))))` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(:idx)` ASSUME_TAC THENL
   [MATCH_MP_TAC INFINITE_SUPERSET THEN EXISTS_TAC `IMAGE Ixn (:num)` THEN
    ASM_SMT_TAC[INFINITE_IMAGE_INJ; num_INFINITE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:real`; `u:real`; `rho:real`; `eta_r:real`]
    (INST_TYPE [`:idx`,`:A`] RH_ACTIVATION_GAIN_BEND_EXISTS_VALID)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(idx)rh_activation_gain_bend`
    (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!i. i IN rh_activation_tent_i t
         ==> SND(rh_activation_tent_head t i) + eta_r <= &0) /\
    (!oj. oj IN ixoption(rh_activation_tent_j t)
          ==> FST(rh_activation_tent_branch t oj) + eta_r <= &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `TT = \theta:idx->real.
      rh_activation_tent_mk
        (ixprod (rh_activation_tent_i t) (rh_activation_gain_bend_i b))
        (ixprod (ixoption (rh_activation_tent_j t))
                (rh_activation_gain_bend_i b) DELETE
         ixpair ixnone (rh_activation_gain_bend_main b))
        (\p. (FST(rh_activation_tent_head t (ixfst p)) +
              rh_activation_gain_bend_slope b (ixsnd p),
              SND(rh_activation_tent_head t (ixfst p)) +
              (rh_activation_gain_bend_intercept b (ixsnd p) +
               theta (ixsnd p))))
        (FST(rh_activation_tent_row t) +
         rh_activation_gain_bend_slope b (rh_activation_gain_bend_main b),
         SND(rh_activation_tent_row t) +
         (rh_activation_gain_bend_intercept b (rh_activation_gain_bend_main b) +
          theta (rh_activation_gain_bend_main b)))
        (\p. (FST(rh_activation_tent_branch t (ixfst p)) +
              rh_activation_gain_bend_slope b (ixsnd p),
              SND(rh_activation_tent_branch t (ixfst p)) +
              (rh_activation_gain_bend_intercept b (ixsnd p) +
               theta (ixsnd p))))` THEN
  SUBGOAL_THEN
   `!theta:idx->real.
            rh_activation_gain_bend_valid (b:(idx)rh_activation_gain_bend)
              d u rho eta_r theta
            ==> rh_activation_tent
                  ((TT:(idx->real)->rh_activation_tent) theta) /\
                !s. rh_activation_tent_f (TT theta) s =
                    rh_activation_tent_f t s +
                    rh_activation_gain_bend_value b theta s /\
                    rh_activation_tent_g (TT theta) s =
                    rh_activation_tent_g t s +
                    rh_activation_gain_bend_value b theta s /\
                    rh_activation_tent_w (TT theta) s =
                    rh_activation_tent_w t s +
                    rh_activation_gain_bend_value b theta s`
  (LABEL_TAC "real") THENL
   [X_GEN_TAC `theta:idx->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_ACTIVATION_GAIN_PERTURB_REALIZE THEN
    MAP_EVERY EXISTS_TAC [`d:real`; `u:real`; `rho:real`; `eta_r:real`] THEN
    EXPAND_TAC "TT" THEN
    ASM_REWRITE_TAC[rh_activation_tent_i; rh_activation_tent_j;
                    rh_activation_tent_head; rh_activation_tent_row;
                    rh_activation_tent_side];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!theta s. rh_activation_gain_bend_valid (b:(idx)rh_activation_gain_bend)
                d u rho eta_r theta /\ &0 <= s /\ s <= u
              ==> &0 < rh_activation_gain_bend_value b theta s /\
                  rh_activation_gain_bend_value b theta s < eta_r * (u + &1)`
  (LABEL_TAC "val") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`b:(idx)rh_activation_gain_bend`; `d:real`; `u:real`;
                   `rho:real`; `eta_r:real`; `theta:idx->real`; `s:real`]
      RH_ACTIVATION_GAIN_BEND_VALID_VALUE_MEM) THEN
    ASM_SMT_TAC[REAL_LTE_TRANS; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!theta. rh_activation_gain_bend_valid (b:(idx)rh_activation_gain_bend)
              d u rho eta_r theta
            ==> rh_activation_tent_valid_cut
                  ((TT:(idx->real)->rh_activation_tent) theta) d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent_valid_cut];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!theta s. rh_activation_gain_bend_valid (b:(idx)rh_activation_gain_bend)
                d u rho eta_r theta /\
              &0 < rh_activation_tent_w
                     ((TT:(idx->real)->rh_activation_tent) theta) s
              ==> d <= s /\ s <= u`
  (LABEL_TAC "supp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "real" (MP_TAC o SPEC `theta:idx->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      MP_TAC(SPEC `s:real` th) THEN MP_TAC(SPEC `u:real` th))) THEN
    REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_TENT_VALID_CUT_NONPOS];
      REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      USE_THEN "val" (MP_TAC o SPECL [`theta:idx->real`; `u:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`(TT:(idx->real)->rh_activation_tent) theta`; `u:real`;
                     `s:real`] RH_ACTIVATION_TENT_G_ANTI) THEN
      ASM_SMT_TAC[rh_activation_tent_w]];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_activation_gain_bend]
    (ASSUME `rh_activation_gain_bend (b:(idx)rh_activation_gain_bend)`)) THEN
  SUBGOAL_THEN `rh_activation_gain_bend_valid (b:(idx)rh_activation_gain_bend)
                  d u rho eta_r (\i. &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_0]; ALL_TAC] THEN
  EXISTS_TAC `rh_activation_gain_bend_i (b:(idx)rh_activation_gain_bend)` THEN
  EXISTS_TAC `rh_activation_gain_bend_center (b:(idx)rh_activation_gain_bend)` THEN
  EXISTS_TAC `\theta:idx->real.
                if rh_activation_gain_bend_valid
                     (b:(idx)rh_activation_gain_bend) d u rho eta_r theta
                then (TT:(idx->real)->rh_activation_tent) theta else t` THEN
  EXISTS_TAC `{theta:idx->real | rh_activation_gain_bend_valid
                 (b:(idx)rh_activation_gain_bend) d u rho eta_r theta}` THEN
  REWRITE_TAC[rh_activation_gain_perturb; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[rh_activation_gain_bend_valid; IN_REAL_INTERVAL];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "real" (MP_TAC o SPEC `theta:idx->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:real` o CONJUNCT2) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN `&0 <= s` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:rh_activation_tent`; `s:real`; `&0`]
      RH_ACTIVATION_TENT_F_MONO) THEN
    ASM_SMT_TAC[RH_ACTIVATION_TENT_F_NEG; rh_activation_tent_w];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:(idx)rh_activation_gain_bend`; `d:real`; `u:real`;
                 `rho:real`; `eta_r:real`; `theta:idx->real`; `s:real`]
    RH_ACTIVATION_GAIN_BEND_VALID_VALUE_MEM) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `rh_activation_tent_w
                   ((TT:(idx->real)->rh_activation_tent) theta) s <= &0` THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "supp" (MP_TAC o SPECL [`theta:idx->real`; `s:real`]) THEN
  ASM_SMT_TAC[IN_REAL_INTERVAL];
    MAP_EVERY X_GEN_TAC [`theta:idx->real`; `ph:idx->real`; `s:real`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:(idx)rh_activation_gain_bend`; `theta:idx->real`; `s:real`]
    RH_ACTIVATION_GAIN_BEND_EXISTS_ACTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:idx` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "real" (MP_TAC o SPEC `theta:idx->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:real` o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "real" (MP_TAC o SPEC `ph:idx->real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:real` o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`b:(idx)rh_activation_gain_bend`; `theta:idx->real`;
                   `ph:idx->real`; `s:real`; `i:idx`]
      RH_ACTIVATION_GAIN_BEND_VALUE_LOSS) THEN
    ASM_SMT_TAC[];
    DISCH_TAC] THEN
  ASM_SMT_TAC[IN_REAL_INTERVAL; rh_activation_gain_bend_valid;
    RH_ACTIVATION_GAIN_BEND_PIECE_LE_VALUE]]);;
