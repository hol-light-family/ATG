(* ========================================================================= *)
(* This file has the two needs lines and nothing else, no definition and no  *)
(* statement, so that a file that needs it loads                             *)
(* Beal/beal_window_price_recession.ml and                                   *)
(* Beal/beal_probe_calculus_raise.ml together.                               *)
(*                                                                           *)
(* Inputs: Beal/beal_window_price_recession.ml (through it                   *)
(* Beal/beal_window_price_mix.ml, Beal/beal_window_price_price.ml,           *)
(* Beal/beal_window_price_system.ml and the files below),                    *)
(* Beal/beal_probe_calculus_raise.ml (the public laws of                     *)
(* beal_pc_read_raise).                                                      *)
(* Needed by Beal/beal_neutral_substitution_transmission.ml and              *)
(* Beal/beal_neutral_substitution_tile.ml.                                   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_recession.ml";;
needs "Beal/beal_probe_calculus_raise.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

type_invention_error := false;;
