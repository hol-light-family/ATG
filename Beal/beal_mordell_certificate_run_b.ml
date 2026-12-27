(* ========================================================================= *)
(* COMPUTATION (a certificate check): the slices a = 0, 1, 19, 23            *)
(* of the exclusion of Beal/beal_mordell_certificate.ml, proved by the       *)
(* prover of Beal/beal_mordell_certificate_tools_c.ml:                       *)
(*     BEAL_MORDELL_CERTIFICATE_SLICE_A0, _A1, _A19, _A23, for a = n :       *)
(*       |- !b c d B m t. ~beal_mordell_case (&n,b,c,d,B) m t                *)
(* This file is independent of the other slice files and can be loaded in    *)
(* a session of its own. Priority: num.                                      *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_CERTIFICATE_SLICE_A0 = beal_mc_slice 0;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A1 = beal_mc_slice 1;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A19 = beal_mc_slice 19;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A23 = beal_mc_slice 23;;
