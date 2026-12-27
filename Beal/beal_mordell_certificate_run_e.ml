(* ========================================================================= *)
(* COMPUTATION (a certificate check): the slices a = 8, 10, 12, 14, 15, 16,  *)
(* 18, 20, 21, 22, 24 of the exclusion of Beal/beal_mordell_certificate.ml,  *)
(* proved by the prover of Beal/beal_mordell_certificate_tools_c.ml:         *)
(*     BEAL_MORDELL_CERTIFICATE_SLICE_A8, _A10, _A12, _A14, _A15, _A16,      *)
(*     _A18, _A20, _A21, _A22, _A24, for a = n :                             *)
(*       |- !b c d B m t. ~beal_mordell_case (&n,b,c,d,B) m t                *)
(* This file is independent of the other slice files and can be loaded in    *)
(* a session of its own. Priority: num.                                      *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_CERTIFICATE_SLICE_A8 = beal_mc_slice 8;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A10 = beal_mc_slice 10;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A12 = beal_mc_slice 12;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A14 = beal_mc_slice 14;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A15 = beal_mc_slice 15;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A16 = beal_mc_slice 16;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A18 = beal_mc_slice 18;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A20 = beal_mc_slice 20;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A21 = beal_mc_slice 21;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A22 = beal_mc_slice 22;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A24 = beal_mc_slice 24;;
