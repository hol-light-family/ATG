(* ========================================================================= *)
(* Log-cardinality formulas for products and function sets, as used for      *)
(* tensor layouts.                                                           *)
(*                                                                           *)
(*   ABC_COST_LOG_NAT_CARD_PROD           products                           *)
(*   ABC_COST_LOG_CARD_FUN_POS            function sets, Y nonempty          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The sets X, Y are FINITE and the cardinality is CARD.                   *)
(* - The product is X CROSS Y for sets of any types, and ixprod X Y for      *)
(*   formats (sets of idx); both are conjuncts of the product theorem,       *)
(*   which has the hypotheses that X and Y are not empty and uses log.       *)
(* - The function set is, for formats, ixpi X (\i. Y) (X a finite set of     *)
(*   any type) and ixpow Y n (functions on the numbers i < n); for sets of   *)
(*   any types it is the set cartesian_product X (\i. Y) of extensional      *)
(*   functions. Y is FINITE (CARD of an infinite set is unspecified).        *)
(*   ABC_COST_LOG_CARD_FUN_POS gives the log form for nonempty Y.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_LOG_NAT_CARD_PROD = prove
 (`(!(X:A->bool) (Y:B->bool).
        FINITE X /\ FINITE Y /\ ~(X = {}) /\ ~(Y = {})
        ==> log(&(CARD(X CROSS Y))) = log(&(CARD X)) + log(&(CARD Y))) /\
   (!(X:idx->bool) (Y:idx->bool).
        FINITE X /\ FINITE Y /\ ~(X = {}) /\ ~(Y = {})
        ==> log(&(CARD(ixprod X Y))) = log(&(CARD X)) + log(&(CARD Y)))`,
  ASM_SMT_TAC[CARD_CROSS; TR_BASIC_CARD_IXPROD; REAL_OF_NUM_MUL; LOG_MUL;
    CARD_EQ_0]);;

let ABC_COST_LOG_CARD_FUN_POS = prove
 (`(!(X:B->bool) (Y:idx->bool).
        FINITE X /\ FINITE Y /\ ~(Y = {})
        ==> log(&(CARD(ixpi X (\i. Y)))) = &(CARD X) * log(&(CARD Y))) /\
   (!(Y:idx->bool) n.
        FINITE Y /\ ~(Y = {})
        ==> log(&(CARD(ixpow Y n))) = &n * log(&(CARD Y))) /\
   (!(X:A->bool) (Y:B->bool).
        FINITE X /\ FINITE Y /\ ~(Y = {})
        ==> log(&(CARD(cartesian_product X (\i. Y)))) =
            &(CARD X) * log(&(CARD Y)))`,
  ASM_SMT_TAC[TR_BASIC_CARD_IXPI; TR_BASIC_CARD_IXPOW;
    TR_BASIC_CARD_CARTESIAN_PRODUCT; NPRODUCT_CONST; REAL_OF_NUM_POW; LOG_POW;
    CARD_EQ_0]);;
