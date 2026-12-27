(* ========================================================================= *)
(* Virtual tags. rh_bose_vtag r TT p n z req: from every finite extension    *)
(* UU of TT (an embedding) and every eps > 0, some path of cost at most eps  *)
(* leads to a system with a tag certificate for the label signal z at tag n, *)
(* with a profile g satisfying req. Virtual tags are monotone in the         *)
(* requirement.                                                              *)
(*                                                                           *)
(*   rh_bose_vtag r TT p n z req       virtual tags                          *)
(*   RH_BOSE_VTAG_MONO                 they are monotone in the requirement  *)
(*                                                                           *)
(* Encoding (RH/rh_activation_gain_path.ml, RH/rh_pressure_tag_defs.ml).     *)
(*  - Bose systems are (A)rh_bose over r:A ring with rows sets of idx, so    *)
(*    the quantification over systems and row maps is over systems UU, VV    *)
(*    and maps e, d:idx->idx. The universally quantified UU is typed by      *)
(*    rh_bose r UU and FINITE (rh_bose_x UU); the existential VV needs no    *)
(*    typing (a path from a valid system ends at a valid one,                *)
(*    RH_BOSE_PATH_BOSE).                                                    *)
(*  - The tag certificate is rh_bose_tag r VV p n x g, with x the signal     *)
(*    rh_signal_c r (rh_bose_l VV) z of the label signal z:idx->A;           *)
(*    requirements are predicates req:pl->bool.                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_activation_gain_path.ml";;
needs "RH/rh_pressure_tag_defs.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_vtag = new_definition
 `rh_bose_vtag (r:A ring) (TT:(A)rh_bose) (p:num) (n:num) (z:idx->A)
               (req:pl->bool) <=>
    !UU e. rh_bose r UU /\ FINITE (rh_bose_x UU) /\ rh_bose_embeds r TT UU e
           ==> !eps. &0 < eps
                     ==> ?VV d. rh_bose_path r UU VV d eps /\
                                ?g. rh_bose_tag r VV p n
                                      (rh_signal_c r (rh_bose_l VV) z) g /\
                                    req g`;;

let RH_BOSE_VTAG_MONO = prove
 (`!(r:A ring) (TT:(A)rh_bose) p n z (req:pl->bool) (req':pl->bool).
        rh_bose_vtag r TT p n z req /\ (!g. req g ==> req' g)
        ==> rh_bose_vtag r TT p n z req'`,
  REWRITE_TAC[rh_bose_vtag] THEN MESON_TAC[]);;
