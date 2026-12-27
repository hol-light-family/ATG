(* ========================================================================= *)
(* Assembly specification (end result of section 8, Proposition Assembly):   *)
(* probes with polynomial certificates give transport data at any required   *)
(* height relative to the log dimensions.                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The specification quantifies over all number fields. No proposition     *)
(*   names it: what it states is the theorem ABC_ASSEMBLY_ASSEMBLY of        *)
(*   ABC/abc_assembly_assemble.ml, encoded as follows; this file binds no    *)
(*   name. The theorem is polymorphic in the type A and quantifies over the  *)
(*   rings k:A ring with field k /\ number_field k. ABC_FINITE_OBSTRUCTION   *)
(*   uses it at A = complex, where ABC/abc_obstruction.ml takes the number   *)
(*   fields (subfields of C).                                                *)
(* - The scale and the seed are valid (abc_scale sc, abc_seed sc seed);      *)
(*   that the seed gives probes over k is abc_seed_gives_probes sc seed k    *)
(*   (ABC/abc_obstruction.ml).                                               *)
(* - The transport data are d:(A,num)abc_cost_data with                      *)
(*   abc_cost_data k sc lab d, lab the set of i < abc_scale_big_n sc; that   *)
(*   they win at the label i is abc_loose_probe_data_wins k sc               *)
(*   (abc_cost_data_to_loose_probe_data d) i, the height h0 is               *)
(*   abc_cost_data_tall lab d h0, and that they are decodable is             *)
(*   abc_cost_data_decodable k sc d.                                         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_obstruction.ml";;
needs "ABC/abc_cost_data.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
