(* ========================================================================= *)
(* Two general lemmas on measurable functions on an abstract measure space:  *)
(* a pointwise limit of a sequence of measurable functions is measurable,    *)
(* and so is a measurable function set to zero outside a measurable set.     *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 37 theorems of this file are kept.   *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureconv.ml";;

let measurel2hilbert_saved_interface = !the_interface;;
prioritize_real();;

let MEASURE_MEASURABLE_POINTWISE_LIMIT = prove
 (`!(m:A measure_space) (f:num->A->real^N) (g:A->real^N).
     (!n. measure_measurable m (f n)) /\
     (!x. x IN measure_carrier m ==> ((\n. f n x) --> g x) sequentially)
     ==> measure_measurable m g`,
  MATCH_ACCEPT_TAC MEASURE_MEASURABLE_SEQUENTIAL_LIMIT);;

let MEASURE_MEASURABLE_CASES_ZERO = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->real^N).
     e IN measure_sets m /\ measure_measurable m f
     ==> measure_measurable m (\x. if x IN e then f x else vec 0)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[measure_measurable]) THEN
  REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\
         (if x IN e then (f:A->real^N) x else vec 0) IN u} =
    (e INTER {x | x IN measure_carrier m /\ f x IN u}) UNION
    (if vec 0 IN u then measure_carrier m DIFF e else {})`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_SETS_UNION; MEASURE_SETS_INTER; MEASURE_SETS_DIFF;
    MEASURE_SETS_CARRIER; MEASURE_SETS_EMPTY]);;

the_interface := measurel2hilbert_saved_interface;;
