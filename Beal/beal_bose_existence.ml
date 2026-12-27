(* ========================================================================= *)
(* The Bose laws and the universal Bose law. The laws are closed theorems    *)
(* of this file, with the typing as hypotheses (they are not bundled in a    *)
(* HOL constant). Every file that uses a law has the needs line of this      *)
(* file, Beal/beal_bose_existence.ml.                                        *)
(*                                                                           *)
(*   the Bose laws                 BEAL_BOSE_LAWS, BEAL_BOSE_LAWS_ASK_SEED,  *)
(*                                 BEAL_BOSE_TENDS_MU,                       *)
(*                                 BEAL_BOSE_TENDS_SEED_LOSS                 *)
(*   the universal Bose law        BEAL_UNIV_BOSE_MU_EQ                      *)
(*                                                                           *)
(* The statements.                                                           *)
(* - The laws of one local model are two predicates (Beal/beal_bose.ml):     *)
(*   beal_lm_bose_laws p Lm and beal_lm_bose_laws_ask_seed (:A) p Lm, which  *)
(*   quantifies over all algebraically closed fields k:A ring of             *)
(*   characteristic 0. So they are two theorems, BEAL_BOSE_LAWS and          *)
(*   BEAL_BOSE_LAWS_ASK_SEED, the second at every type A (it is polymorphic  *)
(*   in A).                                                                  *)
(* - How a law is used in a proof (typing = the hypothesis                   *)
(*   beal_lm_local_model p Lm): a law of beal_lm_bose_laws is                *)
(*   BEAL_LM_BOSE_LAWS_... (MATCH_MP BEAL_BOSE_LAWS typing); a law of        *)
(*   beal_lm_query_laws is BEAL_LM_QUERY_LAWS_... (MATCH_MP                  *)
(*   BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS (MATCH_MP BEAL_BOSE_LAWS typing)); the  *)
(*   law of beal_lm_bose_laws_ask_seed is BEAL_LM_BOSE_LAWS_ASK_SEED         *)
(*   (MATCH_MP BEAL_BOSE_LAWS_ASK_SEED typing) at the type A of the file     *)
(*   that uses it.                                                           *)
(* - BEAL_BOSE_TENDS_MU: every member of the family Lm:Z->beal_lm is a local *)
(*   model at the one prime p; z:(Z)net is a net on any type Z; the          *)
(*   integrals are those of the densities (Beal/beal_lib_meas.ml).           *)
(* - Bose universality: that two local models have the same measures is      *)
(*   !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b), the     *)
(*   form of the hypothesis of the congruence theorems of the functionals of *)
(*   these measures (BEAL_WP_MUX_BASE_COST_CONGR). The proofs give more: the *)
(*   potentials at score 1 are equal (BEAL_LM_BOSE_IMPL_SCALE_EQ_POT,        *)
(*   BEAL_LM_BOSE_IMPL_MU_EQ_LIMIT_POT of Beal/beal_bose_universality.ml),   *)
(*   so the two densities are the same function.                             *)
(*                                                                           *)
(* The proofs: each law is proved in a file below and is cited here.         *)
(*   BEAL_BOSE_LAWS,                 BEAL_LM_BOSE_IMPL_BOSE_LAWS (the two    *)
(*   BEAL_BOSE_LAWS_ASK_SEED         conjuncts), Beal/beal_bose_zoom.ml      *)
(*   BEAL_BOSE_TENDS_MU              BEAL_LM_BOSE_IMPL_TENDS_MU,             *)
(*                                   Beal/beal_bose_zoom.ml                  *)
(*   BEAL_BOSE_TENDS_SEED_LOSS       BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS,      *)
(*                                   Beal/beal_bose_seed_test.ml             *)
(*   BEAL_UNIV_BOSE_MU_EQ            BEAL_LM_BOSE_IMPL_UNIVERSALITY (the     *)
(*                                   second conjunct),                       *)
(*                                   Beal/beal_bose_universality.ml          *)
(*                                                                           *)
(* Inputs: Beal/beal_bose_gauss.ml, Beal/beal_cone_costs.ml,                 *)
(* Beal/beal_cone_costs_b.ml, Beal/beal_bose_zoom.ml,                        *)
(* Beal/beal_bose_universality.ml, and Beal/beal_cone.ml (the cost laws      *)
(* BEAL_CONE_COSTS_...).                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_gauss.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_bose_zoom.ml";;
needs "Beal/beal_bose_universality.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Bose laws.                                                            *)
(* ------------------------------------------------------------------------- *)

(* Every local model has the laws beal_lm_bose_laws *)
let BEAL_BOSE_LAWS = prove
 (`!p (Lm:beal_lm). beal_lm_local_model p Lm ==> beal_lm_bose_laws p Lm`,
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_BOSE_LAWS]);;

(* The law beal_lm_bose_laws_ask_seed, for every type A *)
let BEAL_BOSE_LAWS_ASK_SEED = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm ==> beal_lm_bose_laws_ask_seed (:A) p Lm`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_BOSE_LAWS]);;

(* z is a net on any type Z *)
let BEAL_BOSE_TENDS_MU = prove
 (`!p (Lm:Z->beal_lm) (z:(Z)net) si b f.
        (!i. beal_lm_local_model p (Lm i)) /\
        lib_tendsto b z at_posinfinity /\
        beal_meas_integrable_on beal_prof_log_haar (:real) f
        ==> ((\i. beal_meas_integral_on (beal_lm_mu (Lm i) si (b i)) (:real) f)
             ---> beal_cone_sector_mass si *
                  beal_meas_integral_on beal_prof_log_haar (:real) f) z`,
  MATCH_ACCEPT_TAC BEAL_LM_BOSE_IMPL_TENDS_MU);;

let BEAL_BOSE_TENDS_SEED_LOSS = prove
 (`!(z:(Z)net) p h b s c.
        prime p /\ lib_tendsto b z at_posinfinity /\ &0 < c /\
        eventually (\i. c <= b i * s i) z
        ==> ((\i. beal_bose_seed_loss p h (b i) (s i)) ---> &0) z`,
  MATCH_ACCEPT_TAC BEAL_LM_BOSE_IMPL_TENDS_SEED_LOSS);;

(* ------------------------------------------------------------------------- *)
(* The law of Bose universality.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_UNIV_BOSE_MU_EQ = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v v' t t' s s' p p'
    (Lm:beal_lm) Lm'.
        beal_gauss_system k ka i S /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\ beal_gauss_system_valid k ka i S /\
        v IN tr_arith_fin_place k /\ v' IN tr_arith_fin_place k /\
        &0 < t /\ &0 < t' /\ s IN beal_gauss_system_omega S v t /\
        s' IN beal_gauss_system_omega S v' t' /\
        beal_lm_local_model p Lm /\ beal_lm_local_model p' Lm' /\
        beal_lm_pm Lm = beal_gauss_system_lab S v t s /\
        beal_lm_pm Lm' = beal_gauss_system_lab S v' t' s'
        ==> !si b. beal_meas_eq (beal_lm_mu Lm si b) (beal_lm_mu Lm' si b)`,
  MATCH_ACCEPT_TAC(CONJUNCT2 BEAL_LM_BOSE_IMPL_UNIVERSALITY));;

type_invention_error := false;;
