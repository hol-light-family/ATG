(* ========================================================================= *)
(* The base notions of classical modular forms of FLT are written in         *)
(* the library's constants (Algebra/matrix_groups.ml, Library/sl2z.ml,       *)
(* Modular/), the modular group of FLT/mf_group.ml too, so this file         *)
(* has no theorem left that compares the two vocabularies: it loads the      *)
(* files of FLT up to FLT/mf_heckechar.ml and the library's files            *)
(* Modular/congruence_forms.ml and Modular/hecke_level.ml for the files      *)
(* that need it.                                                             *)
(* ========================================================================= *)

let mf_dictionary_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_heckechar.ml";;
type_invention_error := false;;
needs "Modular/congruence_forms.ml";;
type_invention_error := false;;
needs "Modular/hecke_level.ml";;
type_invention_error := true;;

type_invention_error := mf_dictionary_saved_tie;;
