(* ========================================================================= *)
(* COMPUTATION (a certificate check): the slices a = 3, 4, 11, 17            *)
(* of the exclusion of Beal/beal_mordell_certificate.ml, proved by the       *)
(* prover of Beal/beal_mordell_certificate_tools_c.ml:                       *)
(*     BEAL_MORDELL_CERTIFICATE_SLICE_A3, _A4, _A11, _A17, for a = n :       *)
(*       |- !b c d B m t. ~beal_mordell_case (&n,b,c,d,B) m t                *)
(* This file is independent of the other slice files and can be loaded in    *)
(* a session of its own. Priority: num.                                      *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_CERTIFICATE_SLICE_A3 = beal_mc_slice 3;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A4 = beal_mc_slice 4;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A11 = beal_mc_slice 11;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A17 = beal_mc_slice 17;;
