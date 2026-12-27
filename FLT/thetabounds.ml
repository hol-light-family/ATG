(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: two general  *)
(* lemmas, on locally constant maps and on Schwartz-Bruhat functions (no     *)
(* theta notion).                                                            *)
(*                                                                           *)
(* The statements:                                                           *)
(* TBND_LOCALLY_CONSTANT                                                     *)
(*     For a map f on a topological space, the preimage of every set is open *)
(*     iff every point has an open neighbourhood on which f is constant.     *)
(* TBND_SCHWARTZ_BRUHAT_ADD                                                  *)
(*     The sum of two schwartz_bruhat functions is schwartz_bruhat.          *)
(*                                                                           *)
(* Loading: the nine needs lines below in                                    *)
(* this order (thetasum.ml first: its chain has 100/fourier.ml, which        *)
(* loads only early); the file sets its numeral priorities and puts the      *)
(* interface back at its end.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 80 theorems of this file are kept.   *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetabounds_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/weilvectors.ml";;
type_invention_error := false;;
needs "FLT/weilarch.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := thetabounds_saved_tie;;

let thetabounds_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: locally constant maps.                                    *)
(* ------------------------------------------------------------------------- *)

let TBND_LOCALLY_CONSTANT = prove
 (`!(top:A topology) (f:A->B).
        (!s. open_in top {x | x IN topspace top /\ f x IN s}) <=>
        (!x. x IN topspace top
             ==> ?u. open_in top u /\ x IN u /\ !y. y IN u ==> f y = f x)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `{y:A | y IN topspace top /\ (f:A->B) y IN {f x}}` THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[OPEN_IN_SUBOPEN; OPEN_IN_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Schwartz-Bruhat functions.                                *)
(* ------------------------------------------------------------------------- *)

let TBND_SCHWARTZ_BRUHAT_ADD = prove
 (`!(top:A topology) (f:A->complex) g.
        schwartz_bruhat top f /\ schwartz_bruhat top g
        ==> schwartz_bruhat top (\x. f x + g x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[schwartz_bruhat; TBND_LOCALLY_CONSTANT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "g") ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_INTER];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `(top:A topology) closure_of
        {x | x IN topspace top /\ ~((f:A->complex) x = Cx(&0))} UNION
      top closure_of
        {x | x IN topspace top /\ ~((g:A->complex) x = Cx(&0))}` THEN
    ASM_SMT_TAC[COMPACT_IN_UNION; CLOSED_IN_CLOSURE_OF; CLOSURE_OF_UNION;
      CLOSURE_OF_MONO; COMPLEX_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed, the interface is put     *)
(* back.                                                                     *)
(* ------------------------------------------------------------------------- *)

the_interface := thetabounds_saved_interface;;
