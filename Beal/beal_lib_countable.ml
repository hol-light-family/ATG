(* ========================================================================= *)
(* Countable incompleteness of ultrafilters, for the nets of the tree.       *)
(*                                                                           *)
(*   beal_countable_inter_filter l     the net l is closed under countable   *)
(*                                     intersections                         *)
(*   ~beal_countable_inter_filter u    the hypothesis that u is countably    *)
(*                                     incomplete                            *)
(*   BEAL_COUNTABLE_EXISTS_TENDSTO     if an ultrafilter u is countably      *)
(*                                     incomplete, some function to the      *)
(*                                     natural numbers tends to infinity     *)
(*                                     along u                               *)
(*   BEAL_COUNTABLE_NOT_INTER_FILTER_OF_TENDSTO_REAL                         *)
(*                                     if a real function tends to infinity  *)
(*                                     along a net that is not trivial, the  *)
(*                                     net is countably incomplete           *)
(*   BEAL_COUNTABLE_INTER_FILTER_SEQ   closure under countable               *)
(*                                     intersections, for a sequence of      *)
(*                                     properties                            *)
(*   BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY, BEAL_COUNTABLE_TENDSTO_POSINFINITY *)
(*                                     convergence to infinity along a net   *)
(*                                     (into the natural, the real numbers)  *)
(*                                                                           *)
(* Encoding (Tensor/lib_nets.ml). A filter is a net l; that the set s        *)
(* belongs to the filter is eventually (\x. x IN s) l; an ultrafilter is a   *)
(* net with lib_ultrafilter; that f tends to infinity along u is lib_tendsto *)
(* f u sequentially for f into the natural numbers, lib_tendsto f u          *)
(* at_posinfinity for f into the real numbers.                               *)
(* - beal_countable_inter_filter l: the intersection of every countable      *)
(*   family of sets of the filter belongs to the filter.                     *)
(*   BEAL_COUNTABLE_INTER_FILTER_SEQ is the form for proofs: a sequence of   *)
(*   eventual properties holds eventually for all n at once.                 *)
(* - The two directions are stated separately with the hypotheses they need: *)
(*   BEAL_COUNTABLE_NOT_INTER_FILTER_OF_TENDSTO_REAL holds for every net     *)
(*   that is not trivial (and for a real function tending to infinity: no    *)
(*   integer part is needed), BEAL_COUNTABLE_EXISTS_TENDSTO needs an         *)
(*   ultrafilter.                                                            *)
(*                                                                           *)
(* Inputs: Tensor/lib_nets.ml and Multivariate through Beal/beal_prelude.ml. *)
(* Used in Beal/beal_sector_tap_definitions.ml                               *)
(* (BEAL_COUNTABLE_EXISTS_TENDSTO gives the function to the natural numbers  *)
(* that tends to infinity, beal_stap_seq) and in Beal/beal_scaled_model.ml   *)
(* (BEAL_COUNTABLE_NOT_INTER_FILTER_OF_TENDSTO_REAL for                      *)
(* BEAL_SM_COUNTABLY_INCOMPLETE).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Nets closed under countable intersections.                                *)
(* ------------------------------------------------------------------------- *)

let beal_countable_inter_filter = new_definition
 `beal_countable_inter_filter (l:(A)net) <=>
    !S. COUNTABLE S /\ (!s. s IN S ==> eventually (\x. x IN s) l)
        ==> eventually (\x. x IN INTERS S) l`;;

(* The characterization by sequences of properties: a sequence of eventual   *)
(* properties holds eventually for all n at once                             *)
let BEAL_COUNTABLE_INTER_FILTER_SEQ = prove
 (`!l:(A)net.
        beal_countable_inter_filter l <=>
        !P:num->A->bool.
           (!n. eventually (P n) l) ==> eventually (\x. !n. P n x) l`,
  GEN_TAC THEN REWRITE_TAC[beal_countable_inter_filter] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `P:num->A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `IMAGE (\n:num. {x:A | P n x}) (:num)`) THEN
    ASM_SIMP_TAC[COUNTABLE_IMAGE; NUM_COUNTABLE; FORALL_IN_IMAGE; IN_UNIV;
      INTERS_IMAGE; IN_ELIM_THM; ETA_AX];
    DISCH_TAC THEN X_GEN_TAC `S:(A->bool)->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `S:(A->bool)->bool = {}` THENL
     [ASM_REWRITE_TAC[INTERS_0; IN_UNIV; EVENTUALLY_TRUE]; ALL_TAC] THEN
    MP_TAC(ISPEC `S:(A->bool)->bool` COUNTABLE_AS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `\(n:num) (x:A). x IN (f:num->A->bool) n`) THEN
    REWRITE_TAC[INTERS_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE; IN_UNIV]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Convergence to infinity along a net (for the natural and for the real     *)
(* numbers).                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY = prove
 (`!(f:A->num) l.
        lib_tendsto f l sequentially <=> !n. eventually (\x. n <= f x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_tendsto; EVENTUALLY_SEQUENTIALLY] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\m:num. n <= m`) THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let BEAL_COUNTABLE_TENDSTO_POSINFINITY = prove
 (`!(f:A->real) l.
        lib_tendsto f l at_posinfinity <=> !c. eventually (\x. c <= f x) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lib_tendsto; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `c:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\y:real. c <= y`) THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[EVENTUALLY_MONO]]);;

(* ------------------------------------------------------------------------- *)
(* Countable incompleteness and functions tending to infinity.               *)
(* ------------------------------------------------------------------------- *)

(* if a real function tends to infinity along a net that is not trivial, the *)
(* net is countably incomplete                                               *)
let BEAL_COUNTABLE_NOT_INTER_FILTER_OF_TENDSTO_REAL = prove
 (`!(l:(A)net) (g:A->real).
        ~trivial_limit l /\ lib_tendsto g l at_posinfinity
        ==> ~beal_countable_inter_filter l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY;
              BEAL_COUNTABLE_INTER_FILTER_SEQ; trivial_limit] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\(n:num) (x:A). &n <= (g:A->real) x`) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; REAL_ARCH_LT]);;

(* for an ultrafilter that is countably incomplete, a function to the        *)
(* natural numbers that tends to infinity exists                             *)
let BEAL_COUNTABLE_EXISTS_TENDSTO = prove
 (`!u:(A)net.
        lib_ultrafilter u /\ ~beal_countable_inter_filter u
        ==> ?f:A->num. lib_tendsto f u sequentially`,
  GEN_TAC THEN
  REWRITE_TAC[BEAL_COUNTABLE_INTER_FILTER_SEQ; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `P:num->A->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `\x:A. !n:num. P n x` o
    MATCH_MP LIB_ULTRAFILTER_EVENTUALLY_NOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `\x:A. @n:num. ~(P n x)` THEN
  REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_SEQUENTIALLY] THEN
  SUBGOAL_THEN `!N. eventually (\x:A. !n:num. n < N ==> P n x) u`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT; EVENTUALLY_TRUE;
      TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM;
      FORALL_UNWIND_THM2] THEN
    ASM_REWRITE_TAC[EVENTUALLY_AND; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN
  UNDISCH_TAC `eventually (\x:A. ~(!n:num. P n x)) u` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[]);;

type_invention_error := false;;
