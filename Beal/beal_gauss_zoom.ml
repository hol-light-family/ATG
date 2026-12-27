(* ========================================================================= *)
(* Existence of a simultaneous zoom of a Gauss system                        *)
(* (BEAL_GAUSS_EXISTS_ZOOM): the abstract refinement lemma                   *)
(* (BEAL_MEAN_EXISTS_REFINEMENT) applied to all laws, thermal and            *)
(* cold-simulating, at once, over an iterated-limit net.                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The statement is the existence of a tuple Q with beal_gauss_zoom k S Q  *)
(*   (Beal/beal_gauss_system.ml), under the typing hypothesis                *)
(*   beal_gauss_system k ka i S. It names the types that the proof builds:   *)
(*   the refinement is taken for the net                                     *)
(*   beal_nets_curry sequentially sequentially on num#num and the parameters *)
(*   (K->bool)#(real)option, so the index type of the zoom is the index type *)
(*   of that refinement,                                                     *)
(*    beal_gzoom_ix = (((K->bool)#(real)option)->num#num->W->real)#(num#num) *)
(*   (beal_mref_ix of Beal/beal_mean_refine.ml at P = (K->bool)#(real)option *)
(*   and J = num#num), and the thermal samples Z v kappa are sets of         *)
(*   functions beal_gzoom_ix->W.                                             *)
(* - The construction, for the proof: F = beal_nets_curry sequentially       *)
(*   sequentially (BEAL_NETS_TRIVIAL_LIMIT_CURRY,                            *)
(*   TRIVIAL_LIMIT_SEQUENTIALLY); b x = FST x + 1, t m = inv (&m + &1);      *)
(*   r (NONE) x = t (SND x) and r (SOME kappa) x = kappa / &(b x); the       *)
(*   family of the refinement is Y (v,o) x = Omega v (r o x) with the means  *)
(*   of the system. The hypothesis of BEAL_MEAN_EXISTS_REFINEMENT is for ALL *)
(*   p of the HOL type, so the family is first given a default at the v that *)
(*   are no finite places (Y p x = (:W), m p x = beal_mean_pure w:           *)
(*   BEAL_MEAN_PURE). Then U, b o index, t o SND o index,                    *)
(*   cold v = pr (v,NONE) (z v) with z v chosen in Z (v,NONE)                *)
(*   (BEAL_MEAN_NONEMPTY), Z v kappa = Z (v,SOME kappa), and the last        *)
(*   conjuncts of beal_gauss_zoom from the two last conjuncts of             *)
(*   beal_mean_refinement. The option of the parameters is read by           *)
(*   rh_bot_unbot; the refinement is taken apart into its five components;   *)
(*   one lemma, BEAL_GAUSS_ZOOM_SEQ_LEMMA.                                   *)
(* Inputs: Beal/beal_gauss_system.ml; Beal/beal_mean_refine.ml               *)
(* (BEAL_MEAN_EXISTS_REFINEMENT and the components of a refinement), which   *)
(* needs Beal/beal_lib_nets.ml (beal_nets_curry).                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_system.ml";;
needs "Beal/beal_mean_refine.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The index type that the proof of BEAL_GAUSS_EXISTS_ZOOM builds *)
new_type_abbrev("beal_gzoom_ix",
 `:(((K->bool)#(real)option)->num#num->W->real)#(num#num)`);;

(* A null sequence c / (n + 1) *)
let BEAL_GAUSS_ZOOM_SEQ_LEMMA = prove
 (`!c e. &0 <= c /\ &0 < e
         ==> ?N:num. !n. N <= n ==> abs(c * inv(&n + &1) - &0) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `c / e:real` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[REAL_SUB_RZERO;
    REAL_ABS_MUL; REAL_ABS_INV; real_div; REAL_LT_LDIV_EQ]);;

let BEAL_GAUSS_EXISTS_ZOOM = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S
        ==> ?Q:(beal_gzoom_ix)net#(beal_gzoom_ix->num)#(beal_gzoom_ix->real)#
               ((K->bool)->beal_gzoom_ix->W)#
               ((K->bool)->real->(beal_gzoom_ix->W)->bool)#
               ((K->bool)->real->(beal_gzoom_ix->W)->beal_gzoom_ix->W)#
               ((K->bool)->real->((beal_gzoom_ix->W)->real)->real).
              beal_gauss_zoom k S Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!v t. v IN tr_arith_fin_place (k:K ring)
          ==> beal_mean (beal_gauss_system_omega (S:beal_gsys) v t)
                        (beal_gauss_system_mean S v t)`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_GAUSS_SYSTEM_MEAN]; ALL_TAC] THEN
  ABBREV_TAC `Om = beal_gauss_system_omega (S:beal_gsys)` THEN
  ABBREV_TAC `Mn = beal_gauss_system_mean (S:beal_gsys)` THEN
  ABBREV_TAC
   `Y = \(p:(K->bool)#(real)option) (x:num#num).
          if FST p IN tr_arith_fin_place (k:K ring)
          then (Om:(K->bool)->real->W->bool) (FST p)
                 (if SND p = NONE then inv(&(SND x) + &1)
                  else rh_bot_unbot (&0) (SND p) / &(FST x + 1))
          else (:W)` THEN
  ABBREV_TAC
   `m = \(p:(K->bool)#(real)option) (x:num#num).
          if FST p IN tr_arith_fin_place (k:K ring)
          then (Mn:(K->bool)->real->(W->real)->real) (FST p)
                 (if SND p = NONE then inv(&(SND x) + &1)
                  else rh_bot_unbot (&0) (SND p) / &(FST x + 1))
          else beal_mean_pure (ARB:W)` THEN
  SUBGOAL_THEN
   `(!v x. v IN tr_arith_fin_place (k:K ring)
           ==> (Y:(K->bool)#(real)option->num#num->W->bool) (v,NONE) x =
               Om v (inv(&(SND x) + &1))) /\
    (!v kappa x. v IN tr_arith_fin_place k
                 ==> Y (v,SOME kappa) x = Om v (kappa / &(FST x + 1))) /\
    (!v x. v IN tr_arith_fin_place k
           ==> (m:(K->bool)#(real)option->num#num->(W->real)->real)
                 (v,NONE) x =
               Mn v (inv(&(SND x) + &1))) /\
    (!v kappa x. v IN tr_arith_fin_place k
                 ==> m (v,SOME kappa) x = Mn v (kappa / &(FST x + 1))) /\
    (!p x. beal_mean (Y p x) (m p x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN EXPAND_TAC "m" THEN
    SIMP_TAC[option_DISTINCT; rh_bot_unbot] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[BEAL_MEAN_PURE; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_nets_curry sequentially sequentially`;
    `Y:(K->bool)#(real)option->num#num->W->bool`;
    `m:(K->bool)#(real)option->num#num->(W->real)->real`]
   BEAL_MEAN_EXISTS_REFINEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_NETS_TRIVIAL_LIMIT_CURRY; TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [EXISTS_PAIR_THM] THEN
  REWRITE_TAC[beal_mean_refinement; beal_mean_refinement_u;
              beal_mean_refinement_index; beal_mean_refinement_z;
              beal_mean_refinement_pr; beal_mean_refinement_mean] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ru:(beal_gzoom_ix)net`
   (X_CHOOSE_THEN `Ri:beal_gzoom_ix->num#num`
   (X_CHOOSE_THEN `Rz:(K->bool)#(real)option->(beal_gzoom_ix->W)->bool`
   (X_CHOOSE_THEN
     `Rpr:(K->bool)#(real)option->(beal_gzoom_ix->W)->beal_gzoom_ix->W`
   (X_CHOOSE_THEN
     `Rm:(K->bool)#(real)option->((beal_gzoom_ix->W)->real)->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Rt")
   (CONJUNCTS_THEN2 (LABEL_TAC "Rpr") (CONJUNCTS_THEN2 (LABEL_TAC "Rm")
   (CONJUNCTS_THEN2 (LABEL_TAC "Rcalm") (LABEL_TAC "Rfatou"))))))))))) THEN
  SUBGOAL_THEN
   `?zz:(K->bool)->beal_gzoom_ix->W.
        !v. zz v IN
            (Rz:(K->bool)#(real)option->(beal_gzoom_ix->W)->bool) (v,NONE)`
   (X_CHOOSE_TAC `zz:(K->bool)->beal_gzoom_ix->W`)
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_SMT_TAC[BEAL_MEAN_NONEMPTY];
    ALL_TAC] THEN
  EXISTS_TAC
   `(Ru:(beal_gzoom_ix)net,
     (\j. FST ((Ri:beal_gzoom_ix->num#num) j) + 1),
     (\j. inv(&(SND (Ri j)) + &1)),
     (\v j. (Rpr:(K->bool)#(real)option->(beal_gzoom_ix->W)->beal_gzoom_ix->W)
              (v,NONE) (zz v) j),
     (\v kappa. (Rz:(K->bool)#(real)option->(beal_gzoom_ix->W)->bool)
                  (v,SOME kappa)),
     (\v kappa. Rpr (v,SOME kappa)),
     (\v kappa. (Rm:(K->bool)#(real)option->((beal_gzoom_ix->W)->real)->real)
                  (v,SOME kappa)))` THEN
  ASM_REWRITE_TAC[beal_gauss_zoom; beal_gauss_zoom_u; beal_gauss_zoom_b;
    beal_gauss_zoom_t; beal_gauss_zoom_cold; beal_gauss_zoom_z;
    beal_gauss_zoom_pr; beal_gauss_zoom_mean] THEN
  SUBGOAL_THEN
   `!x:num#num. 0 < FST x + 1 /\ &0 < inv(&(SND x) + &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[lib_tendsto] THEN X_GEN_TAC `q:num->bool` THEN DISCH_TAC THEN
    USE_THEN "Rt" (MP_TAC o SPEC `\z:num#num. (q:num->bool) (FST z + 1)` o
                   REWRITE_RULE[lib_tendsto]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`sequentially`; `sequentially`;
                   `\n:num. (q:num->bool) (n + 1)`]
           BEAL_NETS_EVENTUALLY_FST_CURRY) THEN
    ASM_SMT_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "Rt" (MP_TAC o SPEC
      `\z:num#num. abs(&(FST z + 1) * inv(&(SND z) + &1) - &0) < e` o
      REWRITE_RULE[lib_tendsto]) THEN
    ASM_SIMP_TAC[BEAL_NETS_EVENTUALLY_CURRY; EVENTUALLY_SEQUENTIALLY;
      BEAL_GAUSS_ZOOM_SEQ_LEMMA; REAL_POS];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN INTRO_TAC "vin bdd nn lim" THEN
    REMOVE_THEN "Rcalm" (MP_TAC o SPECL
     [`(v:K->bool,NONE:(real)option)`;
      `(zz:(K->bool)->beal_gzoom_ix->W) v`;
      `\(x:num#num). (f:num->real->W->real) (FST x + 1)
                                           (inv(&(SND x) + &1))`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REWRITE_TAC[BEAL_NETS_EVENTUALLY_CURRY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "lim" (MP_TAC o SPEC `a + 1`) THEN
    REWRITE_TAC[ARITH_RULE `0 < a + 1`; REALLIM_WITHINREAL] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`&1`; `dl:real`] BEAL_GAUSS_ZOOM_SEQ_LEMMA) THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID; EVENTUALLY_SEQUENTIALLY] THEN
    ASM_SMT_TAC[REAL_LT_INV_EQ];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN INTRO_TAC "vin zin bdd nn lim" THEN
    REMOVE_THEN "Rcalm" (MP_TAC o SPECL
     [`(v:K->bool,SOME (kappa:real))`; `z:beal_gzoom_ix->W`;
      `\(x:num#num). (f:num->W->real) (FST x + 1)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`sequentially`; `sequentially`;
      `\n:num. abs((Mn:(K->bool)->real->(W->real)->real) v
                     (kappa / &(n + 1)) ((f:num->W->real) (n + 1)) - &0) < e`]
     BEAL_NETS_EVENTUALLY_FST_CURRY) THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "lim" (MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_SMT_TAC[EVENTUALLY_SEQUENTIALLY];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "Rfatou" (MP_TAC o SPECL
     [`(v:K->bool,SOME (kappa:real))`; `f:beal_gzoom_ix->W->real`;
      `g:(beal_gzoom_ix->W)->real`]) THEN
    ASM_SIMP_TAC[]]);;

type_invention_error := false;;
