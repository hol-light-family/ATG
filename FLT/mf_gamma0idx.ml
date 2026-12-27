(* ========================================================================= *)
(* The index of Gamma0(N) in SL2(Z). For N /= 0,                             *)
(*   [SL2(Z) : Gamma0(N)] = N prod_(p|N) (1 + 1/p)                           *)
(* (GAMMA0_INDEX).                                                           *)
(*                                                                           *)
(* Cosets. For A, B in SL2(Z), Gamma0(N) A = Gamma0(N) B iff N divides c_A   *)
(* d_B - d_A c_B (GAMMA0_COSET_EQ_ROWS).                                     *)
(*                                                                           *)
(* The index. GAMMA0_INDEX is INDEX_MODULAR_CONGRUENCE_SUBGROUP_0 of         *)
(* Modular/congruence.ml.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 24 theorems of this file are kept.   *)

needs "FLT/mf_eishecke.ml";;
needs "FLT/zsigmondy.ml";;
let mf_gamma0idx_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Right cosets of Gamma0(N) through bottom rows.                            *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_COSET_EQ_ROWS = prove
 (`!N A B.
        A IN group_carrier modular_group /\ B IN group_carrier modular_group
        ==> (right_coset modular_group (congruence_subgroup_0 N) A =
             right_coset modular_group (congruence_subgroup_0 N) B <=>
             (&N:int) divides (A$2$1 * B$2$2 - A$2$2 * B$2$1))`,
  SIMP_TAC[RIGHT_COSET_CONGRUENCE_SUBGROUP_0_EQ] THEN REPEAT STRIP_TAC THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The index of Gamma0(N): N prod_{p | N} (1 + 1/p).                         *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_INDEX = prove
 (`!N. ~(N = 0)
       ==> &(CARD (group_cosets modular_group (congruence_subgroup_0 N))) =
           &N * product {p | prime p /\ p divides N} (\p. &1 + inv(&p))`,
  SIMP_TAC[INDEX_MODULAR_CONGRUENCE_SUBGROUP_0]);;

the_interface := mf_gamma0idx_saved_interface;;
