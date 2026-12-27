(* ========================================================================= *)
(* Support file of Beal/beal_sensor_tap_read.ml: the tap reading depends on  *)
(* the tapped function through its FIBRES on the carriers only (its          *)
(* kernel), for functions with values in any two types.                      *)
(*                                                                           *)
(*   BEAL_SENS_SUPPORT_READ_TAP_KERNEL        beal_pc_read_tap L A a f =     *)
(*                                            beal_pc_read_tap L A a g       *)
(*                                            for f, g with equal kernels    *)
(*                                                                           *)
(* Why. A bare tap is the pair (class function of f, h)                      *)
(* (Beal/beal_sensor_multiplexing.ml), so BEAL_WP_TAP_LIST_READ_ASK of       *)
(* Beal/beal_sensor_tap_read.ml compares the tap reading of the class        *)
(* function of f with that of f. The two functions have the same kernel on   *)
(* the carrier. In the model of the probe calculus the request of a tap is   *)
(* the code ixfun X (\z. if f x = f z then Ixn 1 else Ixn 0)                 *)
(* (beal_pci_tap_code), which depends on the kernel only. The same fact for  *)
(* bodies is BEAL_CONE_BODY_TAP_CONGR of Beal/beal_cone_tap.ml.              *)
(* The law is public and proved from the model in                            *)
(* Beal/beal_probe_calculus_reading_laws_x.ml (BEAL_PC_READ_TAP_SEQ_KERNEL;  *)
(* nothing outside the files of the probe calculus                           *)
(* mentions a beal_pci_ constant); this file cites                           *)
(* BEAL_PC_READ_TAP_SEQ_KERNEL and keeps the name                            *)
(* BEAL_SENS_SUPPORT_READ_TAP_KERNEL for Beal/beal_sensor_tap_read.ml.       *)
(* Inputs: Beal/beal_probe_calculus_definitions.ml (beal_pc_read_tap_seq,    *)
(* beal_pc_read_tap; through it beal_pc_envs of                              *)
(* Beal/beal_probe_calculus_series.ml),                                      *)
(* Beal/beal_probe_calculus_reading_laws_x.ml.                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_definitions.ml";;
needs "Beal/beal_probe_calculus_reading_laws_x.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The kernel congruence of beal_pc_read_tap *)
let BEAL_SENS_SUPPORT_READ_TAP_KERNEL = prove
 (`!(L:beal_series) A a (f:I->idx->B) (g:I->idx->C).
        beal_pc_envs A /\
        (!i x y. x IN beal_cone_env_carrier (A i) /\
                 y IN beal_cone_env_carrier (A i)
                 ==> (f i x = f i y <=> g i x = g i y))
        ==> beal_pc_read_tap L A a f = beal_pc_read_tap L A a g`,
  REWRITE_TAC[beal_pc_read_tap; BEAL_PC_READ_TAP_SEQ_KERNEL]);;

type_invention_error := false;;
