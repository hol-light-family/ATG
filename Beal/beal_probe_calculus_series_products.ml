(* ========================================================================= *)
(* The packed series.                                                        *)
(*                                                                           *)
(*   beal_pc_series_pack u v lab       (u:(I)net, v:(J)net,                  *)
(*                                     lab:I->J->beal_pm) the series packed  *)
(*                                     from the series (v,lab i)             *)
(*                                                                           *)
(* Encoding. The packed series lives on the index type I#J with the net      *)
(* beal_asym_tensor u v. The family of series is given by its laboratories   *)
(* lab:I->J->beal_pm, all on the same net v.                                 *)
(* Inputs: Beal/beal_probe_calculus_validity.ml (beal_pc_valid, for          *)
(* BEAL_PC_VALID_PACK), Beal/beal_asymptotic_iteration.ml                    *)
(* (beal_asym_tensor).                                                       *)
(* Theorem: BEAL_PC_VALID_PACK (beal_pc_valid for the series (v,lab i),      *)
(* eventually in u, gives beal_pc_valid for the packed series), proved from  *)
(* BEAL_ASYM_EVENTUALLY_TENSOR; it needs no typing hypothesis (true for any  *)
(* X, b).                                                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_probe_calculus_validity.ml";;
needs "Beal/beal_asymptotic_iteration.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The packed series: the tensor of u and v with lab on the pairs *)
let beal_pc_series_pack = new_definition
 `beal_pc_series_pack (u:(I)net) (v:(J)net) (lab:I->J->beal_pm) =
    (beal_asym_tensor u v,(\z:I#J. lab (FST z) (SND z)))`;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_PC_VALID_PACK = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm) X b.
        eventually (\i. beal_pc_valid (v,lab i) (X i) (b i)) u
        ==> beal_pc_valid (beal_pc_series_pack u v lab)
              (\z. X (FST z) (SND z)) (\z. b (FST z) (SND z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_valid; beal_pc_series_pack;
              BEAL_ASYM_EVENTUALLY_TENSOR] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

type_invention_error := false;;
