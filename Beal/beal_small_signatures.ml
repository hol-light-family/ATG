(* ========================================================================= *)
(* Beal's conjecture: the first three signatures (3,3,3), (3,3,4), (3,4,4).  *)
(*                                                                           *)
(* Needs: Beal/beal_primitive_sum.ml (beal_exclude, beal_primitive_sum) and  *)
(* the theorems                                                              *)
(*   FLT3 (Baker/flt3.ml),                                                   *)
(*   PBEAL_CUBES_FOURTH (Beal/pbeal_cubes_fourth.ml),                        *)
(*   PBEAL_FOURTH_PLUS_CUBE (Beal/pbeal_fourth_plus_cube.ml),                *)
(*   PBEAL_FOURTH_MINUS_CUBE (Beal/pbeal_fourth_minus_cube.ml).              *)
(* These are not restated here.                                              *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   BEAL_EXCLUDE333 : beal_exclude 3 3 3                                    *)
(*   BEAL_EXCLUDE334 : beal_exclude 3 3 4                                    *)
(*   BEAL_EXCLUDE344 : beal_exclude 3 4 4                                    *)
(* In each, the three positions of the sum in a primitive sum are the three  *)
(* cases of the proof; a term moved across is a negative base (odd exponent  *)
(* 3) or a difference of fourth powers.                                      *)
(*                                                                           *)
(* PBEAL_CUBES_FOURTH asks z <> 0 and PBEAL_FOURTH_PLUS_CUBE has no          *)
(* hypothesis on z; both are applied with z > 0.                             *)
(*                                                                           *)
(* Used in Beal/beal_signatures.ml (BEAL_CONJECTURE_OF_SIGNATURE_FAMILIES).  *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/pbeal_cubes_fourth.ml";;
needs "Beal/pbeal_fourth_plus_cube.ml";;
needs "Beal/pbeal_fourth_minus_cube.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Three cubes.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_EXCLUDE333 = prove
 (`beal_exclude 3 3 3`,
  ASM_SMT_TAC[beal_exclude; beal_primitive_sum; EXP_LT_0; FLT3]);;

(* ------------------------------------------------------------------------- *)
(* Two cubes and a fourth power.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_EXCLUDE334 = prove
 (`beal_exclude 3 3 4`,
  REWRITE_TAC[beal_exclude; beal_primitive_sum] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[EXP_LT_0; COPRIME_LEXP; COPRIME_REXP; ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o
    check (is_disj o concl))
  THENL
   [MP_TAC(SPECL [`&a:int`; `--(&b):int`; `&c:int`] PBEAL_CUBES_FOURTH);
    MP_TAC(SPECL [`&b:int`; `--(&a):int`; `&c:int`] PBEAL_CUBES_FOURTH);
    MP_TAC(SPECL [`&a:int`; `&b:int`; `&c:int`] PBEAL_CUBES_FOURTH)] THEN
  REWRITE_TAC[INT_POW_NEG; INT_NEG_EQ_0;
              INTEGER_RULE `!x y:int. coprime(x,--y) <=> coprime(x,y)`] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; num_coprime; COPRIME_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A cube and two fourth powers.                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_EXCLUDE344 = prove
 (`beal_exclude 3 4 4`,
  REWRITE_TAC[beal_exclude; beal_primitive_sum] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[EXP_LT_0; COPRIME_LEXP; COPRIME_REXP; ARITH_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o
    check (is_disj o concl))
  THENL
   [MP_TAC(SPECL [`&b:int`; `&c:int`; `&a:int`] PBEAL_FOURTH_PLUS_CUBE);
    MP_TAC(SPECL [`&b:int`; `&c:int`; `&a:int`] PBEAL_FOURTH_MINUS_CUBE);
    MP_TAC(SPECL [`&c:int`; `&b:int`; `&a:int`] PBEAL_FOURTH_MINUS_CUBE)] THEN
  ASM_SMT_TAC[INT_OF_NUM_POW; num_coprime; COPRIME_SYM]);;
