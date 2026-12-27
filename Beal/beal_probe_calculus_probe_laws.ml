(* ========================================================================= *)
(* Probe calculus: this file has no definition and no statement. It          *)
(* collects Beal/beal_probe_calculus_probe_products.ml,                      *)
(* Beal/beal_probe_calculus_probe_complete.ml,                               *)
(* Beal/beal_probe_calculus_probe_masks.ml and                               *)
(* Beal/beal_probe_calculus_probe_pack.ml for                                *)
(* Beal/beal_probe_calculus_reading_laws.ml.                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_probe_products.ml";;
needs "Beal/beal_probe_calculus_probe_complete.ml";;
needs "Beal/beal_probe_calculus_probe_masks.ml";;
needs "Beal/beal_probe_calculus_probe_pack.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

type_invention_error := false;;
