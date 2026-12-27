(* ========================================================================= *)
(* Exchanging freshly appended row legs with freshly appended tap legs       *)
(* (degree reindexing, independent of coefficients), its effect on degree    *)
(* views, and the decomposition of mask degrees.                             *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_law.ml).                                  *)
(*  - The exchange is rh_pressure_exchange_swap Xs Ys Is Js, defined on the  *)
(*    codes ixinl, ixinr (and 0 off the target sets): by                     *)
(*    RH_PRESSURE_EXCHANGE_SWAP a bijection from the degrees                 *)
(*    rh_graded_degs (ixsum Xs Ys) (ixsum Is Js) to the degrees              *)
(*    rh_graded_degs (ixsum Xs Js) (ixsum Is Ys) that respects               *)
(*    rh_graded_deg_add. The degree with the parts d (on Xs, Is), rr (on     *)
(*    Ys) and ss (on Js) is rh_graded_split_symm Xs Ys Is Js (d,(rr,ss)).    *)
(*  - The effect on degree views (RH_PRESSURE_EXCHANGE_DEGREE_VIEW_SWAP) is  *)
(*    the correspondence of the degree relations (rh_graded_deg_rel, as in   *)
(*    rh_graded_laws), for arrays a with rows ixsum Xs Ys and taps           *)
(*    ixsum Is Js and b with rows ixsum Xs Js and taps ixsum Is Ys.          *)
(*  - In the decomposition of mask degrees                                   *)
(*    (RH_PRESSURE_EXCHANGE_FORALL_MASK_DEGREE) the part with the value k    *)
(*    on the one-element tap set {ixunit} is (\u. k).                        *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_law.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let rh_pressure_exchange_swap = new_definition
 `rh_pressure_exchange_swap (Xs:idx->bool) (Ys:idx->bool) (Is:idx->bool)
                            (Js:idx->bool) (e:(idx->num)#(idx->num)) =
    ((\t. if t IN ixsum Xs Js
          then ixcase (\x. FST e (ixinl x)) (\j. SND e (ixinr j)) t else 0),
     (\t. if t IN ixsum Is Ys
          then ixcase (\i. SND e (ixinl i)) (\y. FST e (ixinr y)) t else 0))`;;

let RH_PRESSURE_EXCHANGE_PAIR_EQ = prove
 (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
  MATCH_ACCEPT_TAC RH_GRADED_PAIR_EQ);;

let RH_PRESSURE_EXCHANGE_SWAP = prove
 (`!Xs Ys Is Js.
        BIJ (rh_pressure_exchange_swap Xs Ys Is Js)
            (rh_graded_degs (ixsum Xs Ys) (ixsum Is Js))
            (rh_graded_degs (ixsum Xs Js) (ixsum Is Ys)) /\
        (!d e. d IN rh_graded_degs (ixsum Xs Ys) (ixsum Is Js) /\
               e IN rh_graded_degs (ixsum Xs Ys) (ixsum Is Js)
               ==> rh_pressure_exchange_swap Xs Ys Is Js
                     (rh_graded_deg_add d e) =
                   rh_graded_deg_add (rh_pressure_exchange_swap Xs Ys Is Js d)
                                     (rh_pressure_exchange_swap Xs Ys Is Js e))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!Ys Js e. rh_pressure_exchange_swap Xs Ys Is Js e IN
              rh_graded_degs (ixsum Xs Js) (ixsum Is Ys)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_pressure_exchange_swap; rh_graded_degs; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Ys Js e. e IN rh_graded_degs (ixsum Xs Js) (ixsum Is Ys)
              ==> rh_pressure_exchange_swap Xs Ys Is Js
                    (rh_pressure_exchange_swap Xs Js Is Ys e) = e`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[RH_PRESSURE_EXCHANGE_PAIR_EQ] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC `t:idx` THEN
    REWRITE_TAC[rh_pressure_exchange_swap] THEN
    ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_pressure_exchange_swap; rh_graded_deg_add; rh_graded_prod_op;
              rh_graded_fun_op] THEN
  ASM_SMT_TAC[PAIR_EQ; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_SWAP_BLOCK = prove
 (`!Xs Ys Is Js d rr ss.
        d IN rh_graded_degs Xs Is /\ (!y. ~(y IN Ys) ==> rr y = 0) /\
        (!j. ~(j IN Js) ==> ss j = 0)
        ==> rh_pressure_exchange_swap Xs Ys Is Js
              (rh_graded_split_symm Xs Ys Is Js (d,(rr,ss))) =
            rh_graded_split_symm Xs Js Is Ys (d,(ss,rr))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_pressure_exchange_swap; rh_graded_split_symm] THEN
  ASM_SMT_TAC[PAIR_EQ; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_SWAP_X = prove
 (`!Xs Ys Is Js e x.
        x IN Xs
        ==> FST (rh_pressure_exchange_swap Xs Ys Is Js e) (ixinl x) =
            FST e (ixinl x)`,
  SIMP_TAC[rh_pressure_exchange_swap; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_SWAP_I = prove
 (`!Xs Ys Is Js e i.
        i IN Is
        ==> SND (rh_pressure_exchange_swap Xs Ys Is Js e) (ixinl i) =
            SND e (ixinl i)`,
  SIMP_TAC[rh_pressure_exchange_swap; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_SWAP_Y = prove
 (`!Xs Ys Is Js e y.
        y IN Ys
        ==> SND (rh_pressure_exchange_swap Xs Ys Is Js e) (ixinr y) =
            FST e (ixinr y)`,
  SIMP_TAC[rh_pressure_exchange_swap; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_SWAP_J = prove
 (`!Xs Ys Is Js e j.
        j IN Js
        ==> FST (rh_pressure_exchange_swap Xs Ys Is Js e) (ixinr j) =
            SND e (ixinr j)`,
  SIMP_TAC[rh_pressure_exchange_swap; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_PRESSURE_EXCHANGE_FORALL_IXSUM = prove
 (`!X Y P. (!x. x IN ixsum X Y ==> P x) <=>
           (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_PRESSURE_EXCHANGE_DEGREE_VIEW_SWAP = prove
 (`!(a:(A)rh_graded) (b:(A)rh_graded) Xs Ys Is Js.
        rh_graded_x a = ixsum Xs Ys /\ rh_graded_i a = ixsum Is Js /\
        rh_graded_x b = ixsum Xs Js /\ rh_graded_i b = ixsum Is Ys /\
        (!x. x IN Xs ==> rh_graded_row a (ixinl x) = rh_graded_row b (ixinl x)) /\
        (!i. i IN Is ==> rh_graded_tap a (ixinl i) = rh_graded_tap b (ixinl i)) /\
        (!y. y IN Ys ==> rh_graded_row a (ixinr y) = rh_graded_tap b (ixinr y)) /\
        (!j. j IN Js ==> rh_graded_tap a (ixinr j) = rh_graded_row b (ixinr j))
        ==> !s d e. d IN rh_graded_degrees a /\ e IN rh_graded_degrees a
                    ==> (rh_graded_deg_rel a s d e <=>
                         rh_graded_deg_rel b s
                           (rh_pressure_exchange_swap Xs Ys Is Js d)
                           (rh_pressure_exchange_swap Xs Ys Is Js e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_graded_deg_rel; IMP_CONJ; RH_PRESSURE_EXCHANGE_FORALL_IXSUM;
    RH_PRESSURE_EXCHANGE_SWAP_X; RH_PRESSURE_EXCHANGE_SWAP_I;
    RH_PRESSURE_EXCHANGE_SWAP_Y; RH_PRESSURE_EXCHANGE_SWAP_J] THEN
  SMT_TAC[]);;

let RH_PRESSURE_EXCHANGE_FORALL_MASK_DEGREE = prove
 (`!P Xs Ys Is.
        (!d jj k. d IN rh_graded_degs Xs Is /\ (!y. ~(y IN Ys) ==> jj y = 0)
                  ==> P (rh_graded_split_symm Xs Ys Is {ixunit}
                           (d,(jj,(\u. k)))))
        ==> !e. e IN rh_graded_degs (ixsum Xs Ys) (ixsum Is {ixunit}) ==> P e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Xs:idx->bool`; `Ys:idx->bool`; `Is:idx->bool`; `{ixunit}`]
               RH_GRADED_SPLIT) THEN
  DISCH_THEN(MP_TAC o SPEC `e:(idx->num)#(idx->num)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`FST (rh_graded_split (e:(idx->num)#(idx->num)))`;
    `FST (SND (rh_graded_split (e:(idx->num)#(idx->num))))`;
    `SND (SND (rh_graded_split (e:(idx->num)#(idx->num)))) ixunit`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SND (rh_graded_split (e:(idx->num)#(idx->num))) IN
                 rh_graded_degs Ys {ixunit}` THEN
    SIMP_TAC[rh_graded_degs; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[rh_graded_split_symm; PAIR_EQ; FUN_EQ_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;
