(* ========================================================================= *)
(* COMPUTATION (a certificate check): the slices a = 2, 7                    *)
(* of the exclusion of Beal/beal_mordell_certificate.ml, proved by the       *)
(* prover of Beal/beal_mordell_certificate_tools_c.ml:                       *)
(*     BEAL_MORDELL_CERTIFICATE_SLICE_A2, _A7, for a = n :                   *)
(*       |- !b c d B m t. ~beal_mordell_case (&n,b,c,d,B) m t                *)
(* This file is independent of the other slice files and can be loaded in    *)
(* a session of its own. Priority: num.                                      *)
(* ========================================================================= *)

needs "Beal/beal_mordell_certificate_tools_c.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_MORDELL_CERTIFICATE_SLICE_A2 = beal_mc_slice 2;;

let BEAL_MORDELL_CERTIFICATE_SLICE_A7 = beal_mc_slice 7;;
