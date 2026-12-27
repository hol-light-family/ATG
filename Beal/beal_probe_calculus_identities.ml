(* ========================================================================= *)
(* The public laws of the probe calculus: finiteness of typed values         *)
(* (BEAL_PC_WORLD_TYPED_FINITE), and two laws of beal_pc_read_realizes       *)
(* (BEAL_PC_READ_REALIZES_ADD_TAP_ZERO_IFF, BEAL_PC_READ_INTERP_OF_SLIDE).   *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_tensor_action.ml (nothing of it is used  *)
(* by the statements), Beal/beal_probe_calculus_definitions.ml (the public   *)
(* constants) and, by the needs lines below, the files of the internal       *)
(* model whose statements the proofs cite (the definitions file loads them   *)
(* already; no file of the model needs a file of the public laws).           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_PC_WORLD_TYPED_FINITE: the value x has values in ARBITRARY types:  *)
(*   x:I->beal_pc_samples->B with a type variable B; the range of x i is     *)
(*   IMAGE (x i) (:beal_pc_samples); eventually along the net of the series  *)
(*   is eventually p (FST L). beal_pc_world_typed is not normalized, so      *)
(*   beal_pc_series L and beal_pc_world L W are hypotheses.                  *)
(* - The two laws of beal_pc_read_realizes: as in                            *)
(*   Beal/beal_probe_calculus_tensor_action.ml (a reading is R with          *)
(*   beal_pc_read L A R, which gives beal_pc_envs A; the bodies b i are      *)
(*   bodies on the carriers of A for all i; the sum of the tap of f at 0 and *)
(*   b is beal_cone_body_add of beal_cone_body_tap M C (vec 0) f and b; f    *)
(*   into arbitrary types is f:I->idx->B; the slide is                       *)
(*   beal_cone_body_slide M t C b c e; the interpolation is                  *)
(*   beal_pc_read_interp L A t R S Rm).                                      *)
(* - In BEAL_PC_READ_INTERP_OF_SLIDE the real t is arbitrary (no hypothesis  *)
(*   0 <= t <= 1).                                                           *)
(* Proofs. Each statement is the statement of the internal model with the    *)
(* same name (BEAL_PC_... from BEAL_PCI_...) after unfolding the public      *)
(* definitions, and is proved from it.                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_saturation_assignments.ml";;
needs "Beal/beal_probe_calculus_read_realization.ml";;
needs "Beal/beal_probe_calculus_read_interpolation.ml";;
needs "Beal/beal_probe_calculus_tensor_action.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_PC_WORLD_TYPED_FINITE = prove
 (`!(L:beal_series) W si (x:I->beal_pc_samples->B).
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_typed L W si x
        ==> eventually (\i. FINITE (IMAGE (x i) (:beal_pc_samples))) (FST L)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_world; beal_pc_world_typed] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_WORLD_TYPED_FINITE);;

(* A tap at vec 0 may be added to the body (f into any type) *)
let BEAL_PC_READ_REALIZES_ADD_TAP_ZERO_IFF = prove
 (`!(L:beal_series) A R b (f:I->idx->B).
        beal_pc_series L /\ beal_pc_read L A R /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i))
        ==> (beal_pc_read_realizes L A R
               (\i. beal_cone_body_add (SND L i) (beal_cone_env_carrier (A i))
                      (beal_cone_body_tap (SND L i) (beal_cone_env_carrier (A i))
                                          (vec 0) (f i))
                      (b i)) <=>
             beal_pc_read_realizes L A R b)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_read; beal_pc_read_realizes] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_READ_REALIZES_ADD_TAP_ZERO_IFF);;

let BEAL_PC_READ_INTERP_OF_SLIDE = prove
 (`!(L:beal_series) A R S Rm b c bm t.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L A S /\
        beal_pc_read L A Rm /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (c i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (bm i)) /\
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L A S c /\
        beal_pc_read_realizes L A Rm bm /\
        eventually
         (\i. beal_cone_body_slide (SND L i) t (beal_cone_env_carrier (A i))
                                   (b i) (c i) (bm i)) (FST L)
        ==> beal_pc_read_interp L A t R S Rm`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_read; beal_pc_read_realizes;
              beal_pc_read_interp] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_READ_INTERP_OF_SLIDE);;

type_invention_error := false;;
