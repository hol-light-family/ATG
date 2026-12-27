(* ========================================================================= *)
(* The device hypotheses of a raw probe.                                     *)
(*                                                                           *)
(*   beal_pc_good M G b e          (M:beal_pm a price model, G:(idx)group,   *)
(*                                 b:beal_body) the body b is good with the  *)
(*                                 error e                                   *)
(*   beal_pc_valid L X b           (L:beal_series, X:I->(idx)group,          *)
(*                                 b:I->beal_body) for every e > 0 the       *)
(*                                 bodies b i are eventually good with the   *)
(*                                 error e                                   *)
(*                                                                           *)
(* Encoding. beal_pc_good is the conjunction of four conditions: separation  *)
(* (beal_cone_body_sep), taps (b is in the taps of a finite set s of sites,  *)
(* FINITE s; <= on bodies is SUBSET), and the two inequalities               *)
(* beal_cone_body_frame_le with the error e for negation and for shear       *)
(* (-x and the sum of the two components of a pair are group_inv G and       *)
(* group_mul G on the codes of pairs). The group is G:(idx)group; that it    *)
(* is a finite abelian group is NOT a conjunct: statements have              *)
(* beal_pc_groups X. BEAL_PC_VALID_PAIR is the unfolding of beal_pc_valid    *)
(* at a pair (u,L).                                                          *)
(* Inputs: Beal/beal_probe_calculus_series.ml; Beal/beal_cone_price.ml       *)
(* (beal_cone_body_frame_le) and through it Beal/beal_cone_separation.ml     *)
(* (beal_cone_body_sep), Beal/beal_cone_tap.ml (beal_cone_body_taps),        *)
(* Beal/beal_cone_body.ml (beal_cone_body_comap, beal_cone_body_add).        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_series.ml";;
needs "Beal/beal_cone_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The four conditions on a body: separation, taps, negation, shear *)
let beal_pc_good = new_definition
 `beal_pc_good (M:beal_pm) (G:(idx)group) (b:beal_body) (e:real) <=>
    beal_cone_body_sep M (group_carrier G) b /\
    (?s. FINITE s /\
         b SUBSET beal_cone_body_taps M (group_carrier G) s (\x:idx. x)) /\
    beal_cone_body_frame_le M (group_carrier G)
      (beal_cone_body_comap M (group_carrier G) (group_carrier G) b
                            (group_inv G)) b e /\
    beal_cone_body_frame_le M
      (ixprod (group_carrier G) (group_carrier G))
      (beal_cone_body_add M (ixprod (group_carrier G) (group_carrier G))
         (beal_cone_body_comap M (group_carrier G)
            (ixprod (group_carrier G) (group_carrier G)) b ixfst)
         (beal_cone_body_comap M (group_carrier G)
            (ixprod (group_carrier G) (group_carrier G)) b
            (\p. group_mul G (ixfst p) (ixsnd p))))
      (beal_cone_body_add M (ixprod (group_carrier G) (group_carrier G))
         (beal_cone_body_comap M (group_carrier G)
            (ixprod (group_carrier G) (group_carrier G)) b ixfst)
         (beal_cone_body_comap M (group_carrier G)
            (ixprod (group_carrier G) (group_carrier G)) b ixsnd)) e`;;

(* The bodies b i are eventually good, for every error e > 0 *)
let beal_pc_valid = new_definition
 `beal_pc_valid (L:beal_series) (X:I->(idx)group) (b:I->beal_body) <=>
    !e. &0 < e
        ==> eventually (\i. beal_pc_good (SND L i) (X i) (b i) e) (FST L)`;;

let BEAL_PC_VALID_PAIR = prove
 (`!(u:(I)net) (L:I->beal_pm) X b.
        beal_pc_valid (u,L) X b <=>
        !e. &0 < e ==> eventually (\i. beal_pc_good (L i) (X i) (b i) e) u`,
  REWRITE_TAC[beal_pc_valid]);;

type_invention_error := false;;
