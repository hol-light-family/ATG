(* ========================================================================= *)
(* The probe calculus: a law of the public constants next to those of        *)
(* Beal/beal_probe_calculus_reading_laws_a.ml, _b.ml, _c.ml. A law belongs   *)
(* here when a file above the probe calculus needs it as a statement about   *)
(* the public constants and its proof unfolds their definitions (nothing     *)
(* outside the files of the probe calculus mentions a beal_pci_ constant).   *)
(*                                                                           *)
(*   BEAL_PC_READ_TAP_SEQ_KERNEL   beal_pc_read_tap_seq L A s f =            *)
(*                                 beal_pc_read_tap_seq L A s g for f, g     *)
(*                                 with the same kernel on the carriers      *)
(*                                 (values in any two types)                 *)
(*                                                                           *)
(* It is for the files Beal/beal_sensor_*.ml, where a bare tap is the        *)
(* pair (class function of f, h), so that the tap reading of the class       *)
(* function of f is compared with that of f. It follows from the model:      *)
(* the request of a tap is the code                                          *)
(* ixfun X (\z. if f x = f z then Ixn 1 else Ixn 0), which depends on the    *)
(* kernel only.                                                              *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml.                          *)
(* Used in Beal/beal_sensor_support_tap_kernel.ml (which cites               *)
(* BEAL_PC_READ_TAP_SEQ_KERNEL).                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* the kernel congruence of beal_pc_read_tap_seq *)
let BEAL_PC_READ_TAP_SEQ_KERNEL = prove
 (`!(L:beal_series) A s (f:I->idx->B) (g:I->idx->C).
        beal_pc_envs A /\
        (!i x y. x IN beal_cone_env_carrier (A i) /\
                 y IN beal_cone_env_carrier (A i)
                 ==> (f i x = f i y <=> g i x = g i y))
        ==> beal_pc_read_tap_seq L A s f = beal_pc_read_tap_seq L A s g`,
  REWRITE_TAC[beal_pc_envs] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_read_tap_seq; beal_pci_read_tap_seq; beal_pci_read_mk;
              beal_pci_request_tap; beal_pci_request_of_body;
              beal_pci_request_grp; beal_pci_request_raw;
              beal_pci_request_fun; beal_pci_tap_code; FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `x:beal_val`] THEN
  ASM_CASES_TAC `!i w. (x:beal_val) i w IN beal_cone_env_carrier (A i)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i w. ixfun (beal_cone_env_carrier ((A:I->beal_env) i))
            (\z. if (f:I->idx->B) i ((x:beal_val) i w) = f i z
                 then Ixn 1 else Ixn 0) =
          ixfun (beal_cone_env_carrier (A i))
            (\z. if (g:I->idx->C) i (x i w) = g i z then Ixn 1 else Ixn 0)`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_EQ]);;

type_invention_error := false;;
