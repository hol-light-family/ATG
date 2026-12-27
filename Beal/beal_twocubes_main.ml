(* ========================================================================= *)
(* Beal's conjecture: signature (3,3,k), k a prime >= 5, is excluded; the    *)
(* height bound is the theorem BEAL_TWOCUBES_BOUND_NORM of the bridge        *)
(* (Beal/beal_cyclic_twocubes_height.ml), cited in BEAL_TWOCUBES_EXCLUDE.    *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_TWOCUBES_EXCLUDE:                                                  *)
(*   x^3 + y^3 = z^k has no solution in coprime integers with x, y nonzero,  *)
(*   z > 0, k a prime >= 5.                                                  *)
(* - BEAL_TWOCUBES_EXCLUDE33K:                                               *)
(*       !k. prime k /\ 5 <= k ==> beal_exclude 3 3 k                        *)
(*                                                                           *)
(* Both statements are proved here from the statements of                    *)
(* Beal/beal_twocubes_data.ml, Beal/beal_twocubes_finite.ml and              *)
(* Beal/beal_cyclic_twocubes_height.ml.                                      *)
(* Used in Beal/beal_main.ml (BEAL_MAIN_OF_SPECTRAL), the assembly of the    *)
(* conjecture.                                                               *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_primitive_sum.ml";;
needs "Beal/beal_twocubes_data.ml";;
needs "Beal/beal_twocubes_finite.ml";;
needs "Beal/beal_cyclic_twocubes_height.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* x^3 + y^3 = z^k has no solution in integers (x, y coprime and nonzero,    *)
(* z > 0).                                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_EXCLUDE = prove
 (`!k (x:int) (y:int) (z:int).
          prime k /\ 5 <= k /\ ~(x = &0) /\ ~(y = &0) /\ &0 < z /\
          coprime(x,y) /\ x pow 3 + y pow 3 = z pow k
          ==> F`,
  ASM_SMT_TAC[BEAL_TWOCUBES_BOUND_NORM; BEAL_TWOCUBES_EXISTS_SOLUTION;
    BEAL_TWOCUBES_NORMALIZED; BEAL_TWOCUBES_IMPOSSIBLE]);;

(* ------------------------------------------------------------------------- *)
(* The signature (3,3,k) is excluded.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_EXCLUDE33K = prove
 (`!k. prime k /\ 5 <= k ==> beal_exclude 3 3 k`,
  let tac x y =
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; x; y; `&c:int`]) THEN
    ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ;
                    INT_COPRIME_RNEG; GSYM num_coprime] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num` o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_POW] THEN
    SPEC_TAC(`(&c:int) pow k`,`t:int`) THEN GEN_TAC THEN
    CONV_TAC INT_RING in
  ASSUME_TAC BEAL_TWOCUBES_EXCLUDE THEN
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_exclude; beal_primitive_sum] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~(k = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= k` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EXP_LT_0; COPRIME_LEXP; COPRIME_REXP; ARITH_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `coprime(b:num,a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC; ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC; ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THENL
   [tac `&a:int` `--(&b):int`;
    tac `&b:int` `--(&a):int`;
    tac `&a:int` `&b:int`]);;
