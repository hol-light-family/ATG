(* ========================================================================= *)
(* Counting bounds for the clock circuit construction: the number of         *)
(* distinct splittings of a bounded multiset                                 *)
(* (RH_CLOCK_WINDOW_CARD_ANTIDIAGONAL_LE), and a finite set of all the       *)
(* template terms within the degree bounds, of controlled size               *)
(* (RH_CLOCK_WINDOW_EXISTS_TERM_FINSET).                                     *)
(*                                                                           *)
(* Encoding. Multisets are those of RH/rh_clock_window_series.ml (count      *)
(* functions s:A->num with finite support, rh_clock_window_multiset), terms  *)
(* and their bounds those of RH/rh_clock_window_definitions.ml (the record   *)
(* rh_clock_window_term with the validity rh_clock_window_term B e, and      *)
(* rh_clock_window_term_bounds B m k e).                                     *)
(*  - RH_CLOCK_WINDOW_CARD_ANTIDIAGONAL_LE: X is a finite set containing     *)
(*    the support of s. The splittings of s (the pairs (t, s - t)) are       *)
(*    counted by the set of the t <= s (rh_clock_window_mset_le), in         *)
(*    bijection with them, which is the index set of the coefficient of a    *)
(*    product in RH_CLOCK_WINDOW_SERIES_COEFF_MUL.                           *)
(*  - RH_CLOCK_WINDOW_EXISTS_TERM_FINSET: s is a finite set of terms, whose  *)
(*    members are exactly the valid terms satisfying the bounds.             *)
(*  - The counts are those of function spaces and products, CARD_FUNSPACE    *)
(*    and CARD_CROSS; auxiliary lemma RH_CLOCK_WINDOW_COUNT_LE_CARD (a       *)
(*    multiplicity is at most the cardinal).                                 *)
(*                                                                           *)
(* Priority: prioritize_num (counts and cardinals).                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_window_definitions.ml";;
needs "RH/rh_clock_window_span.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let RH_CLOCK_WINDOW_COUNT_LE_CARD = prove
 (`!(s:A->num) x. rh_clock_window_multiset s
                  ==> s x <= rh_clock_window_mset_card s`,
  MATCH_ACCEPT_TAC RH_CLOCK_WINDOW_SPAN_COUNT_LE_CARD);;

let RH_CLOCK_WINDOW_CARD_ANTIDIAGONAL_LE = prove
 (`!(X:A->bool) (s:A->num) n.
        FINITE X /\ rh_clock_window_multiset s /\
        (!x. ~(s x = 0) ==> x IN X) /\ rh_clock_window_mset_card s <= n
        ==> FINITE {t | rh_clock_window_mset_le t s} /\
            CARD {t | rh_clock_window_mset_le t s} <= (n + 1) EXP CARD X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `FF = {t:A->num | (!x. x IN X ==> t x IN 0..n) /\
                               (!x. ~(x IN X) ==> t x = 0)}` THEN
  SUBGOAL_THEN `FINITE(FF:(A->num)->bool) /\
                CARD FF = (n + 1) EXP CARD(X:A->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_NUMSEG; CARD_NUMSEG;
      SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `{t | rh_clock_window_mset_le t s} SUBSET (FF:(A->num)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; rh_clock_window_mset_le; IN_NUMSEG;
                LE_0] THEN
    X_GEN_TAC `t:A->num` THEN DISCH_TAC THEN CONJ_TAC THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_COUNT_LE_CARD];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; CARD_SUBSET]);;

let RH_CLOCK_WINDOW_EXISTS_TERM_FINSET = prove
 (`!B m k.
        0 < k /\ B <= 2 * k
        ==> ?s. FINITE s /\
                (!e. e IN s <=>
                     rh_clock_window_term B e /\
                     rh_clock_window_term_bounds B m k e) /\
                CARD s <= (2 * k + 1) EXP (2 * B + 4)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{e | rh_clock_window_term B e /\
                   rh_clock_window_term_bounds B m k e}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC `FF = {f:rh_clock_letter->num |
                    (!x. x IN rh_clock_letters B ==> f x IN 0..2 * k) /\
                    (!x. ~(x IN rh_clock_letters B) ==> f x = 0)}` THEN
  ABBREV_TAC `TT = (FF:(rh_clock_letter->num)->bool) CROSS {j | j < B} CROSS
                   (0..2 * k) CROSS (:bool)` THEN
  SUBGOAL_THEN `FINITE (TT:((rh_clock_letter->num)#num#num#bool)->bool) /\
                CARD TT = (2 * k + 1) EXP (2 * B + 1) * B * (2 * k + 1) * 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN EXPAND_TAC "FF" THEN
    ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FINITE_FUNSPACE; CARD_FUNSPACE;
      FINITE_NUMSEG; CARD_NUMSEG; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; FINITE_BOOL;
      CARD_BOOL; RH_CLOCK_LETTER_CARD; SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{e | rh_clock_window_term B e /\ rh_clock_window_term_bounds B m k e} SUBSET
    IMAGE (\p. rh_clock_window_term_mk (FST p) (FST(SND p)) (FST(SND(SND p)))
                                       (SND(SND(SND p)))) TT`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `e:rh_clock_window_term` THEN
    REWRITE_TAC[rh_clock_window_term; rh_clock_window_term_bounds] THEN
    STRIP_TAC THEN
    EXISTS_TAC `(rh_clock_window_term_slots e, rh_clock_window_term_pad e,
                 rh_clock_window_term_high e, rh_clock_window_term_extra e)` THEN
    REWRITE_TAC[RH_CLOCK_WINDOW_TERM_EXT; rh_clock_window_term_slots;
                rh_clock_window_term_pad; rh_clock_window_term_high;
                rh_clock_window_term_extra] THEN
    EXPAND_TAC "TT" THEN EXPAND_TAC "FF" THEN
    REWRITE_TAC[IN_CROSS; IN_ELIM_THM; IN_UNIV; IN_NUMSEG; LE_0] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:rh_clock_letter` THEN DISCH_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN
      ASM_SMT_TAC[RH_CLOCK_WINDOW_COUNT_LE_CARD];
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD(TT:((rh_clock_letter->num)#num#num#bool)->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_SUBSET; CARD_IMAGE_LE; FINITE_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(2 * k + 1) EXP (2 * B + 4) =
                (2 * k + 1) EXP (2 * B + 1) *
                (2 * k + 1) * (2 * k + 1) * (2 * k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 * B + 4 = SUC(SUC(SUC(2 * B + 1)))`; EXP; MULT_AC];
    ALL_TAC] THEN
  ASM_SMT_TAC[LE_MULT2]);;
