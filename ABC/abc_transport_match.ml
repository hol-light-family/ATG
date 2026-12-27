(* ========================================================================= *)
(* Matching empirical distributions by a permutation (Section 7): the loss   *)
(* is the fraction unmatched. abc_transport_match is symmetric               *)
(* (ABC_TRANSPORT_MATCH_SYMM) and stable under maps                          *)
(* (ABC_TRANSPORT_MATCH_MAP), and a partial matching on a good set suffices  *)
(* when the first list is injective (ABC_TRANSPORT_MATCH_OF_PARTIAL).        *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_core.ml): the lists are indexed by a      *)
(* finite set s (hypothesis FINITE s); injectivity of x is injectivity on    *)
(* s, the exceptional indices are given by bad:I->bool, and the witness j    *)
(* is j IN s.                                                                *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_core.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_MATCH_SYMM = prove
 (`!(s:I->bool) (x:I->G) y l.
        FINITE s /\ abc_transport_match s x y l
        ==> abc_transport_match s y x l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_match] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:I->I` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `inverse(e:I->I)` THEN ASM_SIMP_TAC[PERMUTES_INVERSE] THEN
  SUBGOAL_THEN
   `{i | i IN s /\ ~((y:I->G) i = x(inverse(e:I->I) i))} =
    IMAGE e {i | i IN s /\ ~(x i = y(e i))}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; PERMUTES_INVERSES;
      PERMUTES_IN_IMAGE];
    ASM_SIMP_TAC[CARD_IMAGE_INJ; FINITE_RESTRICT;
      PERMUTES_INJECTIVE]]);;

let ABC_TRANSPORT_MATCH_MAP = prove
 (`!(s:I->bool) (x:I->G) y l (f:G->H).
        FINITE s /\ abc_transport_match s x y l
        ==> abc_transport_match s (\i. f(x i)) (\i. f(y i)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_match] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:I->I` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `e:I->I` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD {i | i IN s /\ ~((x:I->G) i = y((e:I->I) i))})` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* A partial matching on the good set suffices when x is injective. *)

let ABC_TRANSPORT_MATCH_EXTEND_PERM = prove
 (`!(s:I->bool) (g:I->bool) (f:I->I).
        FINITE s /\ g SUBSET s /\ (!i. i IN g ==> f i IN s) /\
        (!i j. i IN g /\ j IN g /\ f i = f j ==> i = j)
        ==> ?e. e permutes s /\ !i. i IN g ==> e i = f i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s DIFF (g:I->bool)`; `s DIFF IMAGE (f:I->I) g`]
         CARD_EQ_BIJECTION) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FINITE_DIFF th]) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `IMAGE (f:I->I) g SUBSET s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[CARD_DIFF; CARD_IMAGE_INJ; FINITE_SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `h:I->I` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\i:I. if i IN g then (f:I->I) i
                    else if i IN s then (h:I->I) i else i` THEN
  ASM_SMT_TAC[PERMUTES_FINITE_INJECTIVE; IN_IMAGE]);;

let ABC_TRANSPORT_MATCH_OF_PARTIAL = prove
 (`!(s:I->bool) (x:I->G) y l bad.
        FINITE s /\
        (!i j. i IN s /\ j IN s /\ x i = x j ==> i = j) /\
        &(CARD {i | i IN s /\ bad i}) <= l * &(CARD s) /\
        (!i. i IN s /\ ~bad i ==> ?j. j IN s /\ y j = x i)
        ==> abc_transport_match s x y l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `f:I->I`)))) THEN
  MP_TAC(ISPECL [`s:I->bool`; `{i:I | i IN s /\ ~((bad:I->bool) i)}`; `f:I->I`]
         ABC_TRANSPORT_MATCH_EXTEND_PERM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:I->I` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[abc_transport_match] THEN EXISTS_TAC `e:I->I` THEN
  ASM_SMT_TAC[CARD_SUBSET; FINITE_RESTRICT]);;
