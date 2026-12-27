(* ========================================================================= *)
(* COMPUTATION (a certificate check): the slices a = 5, 6, 9, 13             *)
(* of the exclusion of Beal/beal_mordell_certificate.ml, proved by the       *)
(* prover of Beal/beal_mordell_certificate_tools_c.ml:                       *)
(*     BEAL_MORDELL_CERTIFICATE_SLICE_A5, _A6, _A9, _A13, for a = n :        *)
(*       |- !b c d B m t. ~beal_mordell_case (&n,b,c,d,B) m t                *)
(* This file is independent of the other slice files and can be loaded in    *)
(* a session of its own. Priority: num.                                      *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_CERTIFICATE_SLICE_A5 = beal_mc_slice 5;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A6 = beal_mc_slice 6;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A9 = beal_mc_slice 9;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A13 = beal_mc_slice 13;;
