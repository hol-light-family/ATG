(* ========================================================================= *)
(* The public laws of the probe calculus: shifting a world that assigns a    *)
(* letter (BEAL_PC_WORLD_ASSIGNS_SHIFT_SEQ_IFF,                              *)
(* BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF).                                         *)
(*                                                                           *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (the public constants of  *)
(* the probe calculus) and, by the needs line below,                         *)
(* Beal/beal_probe_calculus_probe_tap.ml, the file of the internal model     *)
(* with the statement that the proof cites (the definitions file loads it    *)
(* already; no file of the model needs a file of the public laws).           *)
(*                                                                           *)
(* Encoding. A world is W:beal_pc_world with beal_pc_world L W, a series is  *)
(* L:beal_series with beal_pc_series L; the shifted worlds are               *)
(* beal_pc_world_shift_seq W s and beal_pc_world_shift W a; the negative of  *)
(* a sequence s of points of the plane is \i. --(s i). The family A is ANY   *)
(* family of environments and x is any x:beal_val: beal_pc_world_assigns is  *)
(* not normalized, and the locality of an assignment does not use that x     *)
(* stays in the carriers. beal_pc_series L and beal_pc_world L W are         *)
(* hypotheses (beal_pc_world_assigns does not imply that W is a world of the *)
(* series, and the shift law of a context is a law of the valid charts above *)
(* the root). That a shifted world is a world is BEAL_PC_WORLD_SHIFT_SEQ,    *)
(* BEAL_PC_WORLD_SHIFT of Beal/beal_probe_calculus_reading_laws_a.ml.        *)
(* Proofs. BEAL_PC_WORLD_ASSIGNS_SHIFT_SEQ_IFF is the statement of the       *)
(* internal model BEAL_PCI_WORLD_ASSIGNS_SHIFT_SEQ_IFF after unfolding the   *)
(* public definitions, and is proved from it;                                *)
(* BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF follows from it by the definitions of     *)
(* beal_pc_world_shift and beal_pc_world_at.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_probe_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_PC_WORLD_ASSIGNS_SHIFT_SEQ_IFF = prove
 (`!(L:beal_series) W A x s.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_assigns L W A x
        ==> (beal_pc_world_assigns L (beal_pc_world_shift_seq W s) A x <=>
             beal_pc_world_at_seq L W (\i. --(s i)) x)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_pc_world; beal_pc_world_assigns;
              beal_pc_world_shift_seq; beal_pc_world_at_seq] THEN
  MATCH_ACCEPT_TAC BEAL_PCI_WORLD_ASSIGNS_SHIFT_SEQ_IFF);;

let BEAL_PC_WORLD_ASSIGNS_SHIFT_IFF = prove
 (`!(L:beal_series) W A x a.
        beal_pc_series L /\ beal_pc_world L W /\
        beal_pc_world_assigns L W A x
        ==> (beal_pc_world_assigns L (beal_pc_world_shift W a) A x <=>
             beal_pc_world_at L W (--a) x)`,
  ASM_SIMP_TAC[beal_pc_world_shift; beal_pc_world_at;
    BEAL_PC_WORLD_ASSIGNS_SHIFT_SEQ_IFF]);;

type_invention_error := false;;
