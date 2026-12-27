(* ========================================================================= *)
(* Path credits for window coefficients. A path grading (a pot) of matrices  *)
(* induces a grading of series by the number of slots and a score of the     *)
(* slots (rh_clock_window_scored). If each color matrix has the right        *)
(* grade, all factors and windows are graded; a window gains one credit at   *)
(* a slot from the blocks of displacement >= a (or < b) alone                *)
(* (RH_CLOCK_WINDOW_SCORED_SLOT). If a low color splits as lo + mid + hi as  *)
(* in a window test, a window coefficient with at least m low slots of the   *)
(* chosen chunk has full credit m (RH_CLOCK_WINDOW_FULL_CREDIT; expand by    *)
(* multilinearity: a side piece gives full credit by the slot gain,          *)
(* otherwise each mid gives one credit).                                     *)
(*                                                                           *)
(* Encoding (RH/rh_clock_window_cancellation.ml and the files it loads).     *)
(* Rings are srings r:R sring, cells a finite set c:C->bool, letters         *)
(* TT:A->C->C->R; the matrices and the series over them are                  *)
(* rh_clock_matrix_sring r c and                                             *)
(* rh_clock_window_series (rh_clock_matrix_sring r c); the operations on     *)
(* series and matrices are rh_clock_window_series_pull,                      *)
(* rh_clock_window_cut, rh_clock_window_iterate, _fast, _slow,               *)
(* _fast_factor, _slow_factor, _window,                                      *)
(* rh_clock_window_series_expo (rh_clock_matrix_sring r c),                  *)
(* rh_clock_window_series_coeff, rh_clock_window_series_d x, rh_clock_mask.  *)
(* The letters pulled back along sg are TT o sg. A pot is gr with            *)
(* rh_clock_pot r c gr (its grade at d, h is gr d h); the window test is     *)
(* rh_clock_window_test (RH/rh_clock_window_api.ml).                         *)
(*  - The path grade at d:num#num is rh_clock_window_path_grade gr d =       *)
(*    gr (FST d) (SND d).                                                    *)
(*  - Alphabets. The series are indexed by multisets of a HOL type A and     *)
(*    the alphabet is a set X:A->bool (the letters of the clock are          *)
(*    rh_clock_letters B inside the type rh_clock_letter).                   *)
(*    rh_clock_window_scored X gr sc d f says: at every multiset s           *)
(*    supported in X the coefficient lies in                                 *)
(*    gr (card s + FST d) (sc s + SND d). The score is a function            *)
(*    sc:(A->num)->num with the predicate rh_clock_window_score_hom X sc     *)
(*    (additive on multisets supported in X). For the letters of the clock,  *)
(*    X = rh_clock_letters B, so that letter matrices need only be           *)
(*    constrained on the alphabet, as in rh_clock_window_test. Hypotheses    *)
(*    on letters (matrices over c, grades, commutation) are asked on X.      *)
(*    The zero score is \s. 0, and the score of the singleton multiset of    *)
(*    x is sc (rh_clock_window_mset_cons x rh_clock_window_mset_empty).      *)
(*  - The count of l in s is s l; the number of slots of s is                *)
(*    rh_clock_window_mset_card s.                                           *)
(*  - FINITE c, the pot predicate and letter matrices over c are explicit    *)
(*    hypotheses. The pull lemmas RH_CLOCK_WINDOW_PULL_... are stated over   *)
(*    types (all letters constrained).                                       *)
(*    RH_CLOCK_WINDOW_CREDIT_SCORED_ITERATE and                              *)
(*    RH_CLOCK_WINDOW_CREDIT_FULL_AUX are internal.                          *)
(*                                                                           *)
(* Priority: prioritize_real (times and thresholds); naturals are typed.     *)
(* ========================================================================= *)
(* Pruned for this repository: 54 of the 56 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_window_cancellation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Changing alphabet.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CREDIT_MEM_COUNT = prove
 (`!(x:A) l. MEM x l ==> ~(LENGTH (FILTER (\y. y = x) l) = 0)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; RH_CLOCK_WINDOW_COUNT_CLAUSES] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> ~(m + n = 0)`] THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_CREDIT_TO_LIST_SUPP = prove
 (`!(s:A->num) x.
        rh_clock_window_multiset s /\ MEM x (rh_clock_window_mset_to_list s)
        ==> ~(s x = 0)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_TO_LIST; RH_CLOCK_WINDOW_CREDIT_MEM_COUNT]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_EXPO = prove
 (`!(r:R sring) (X:A->bool) TT TT'.
        (!x. x IN X ==> TT x = TT' x)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_expo r TT s =
                    rh_clock_window_series_expo r TT' s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_clock_window_series_expo] THEN
  ASM_SMT_TAC[MAP_EQ; ALL_MEM; RH_CLOCK_WINDOW_CREDIT_TO_LIST_SUPP]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_MUL = prove
 (`!(r:R sring) (X:A->bool) f g f' g'.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> f s = f' s) /\
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> g s = g' s)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_mul r f g s =
                    rh_clock_window_series_mul r f' g' s`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_clock_window_series_mul] THEN
  ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_WINDOW_MSET_LE_MULTISET; rh_clock_window_mset_le;
    rh_clock_window_mset_sub]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_ADD = prove
 (`!(r:R sring) (X:A->bool) f g f' g'.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> f s = f' s) /\
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> g s = g' s)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_add r f g s =
                    rh_clock_window_series_add r f' g' s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_clock_window_series_add]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_NEG = prove
 (`!(r:R sring) (X:A->bool) f f'.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> f s = f' s)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_series_neg r f s =
                    rh_clock_window_series_neg r f' s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_clock_window_series_neg]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u n (X:A->bool) f f'.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> f s = f' s)
        ==> !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                ==> rh_clock_window_cut r c side t u n f s =
                    rh_clock_window_cut r c side t u n f' s`,
  ASM_SMT_TAC[rh_clock_window_cut; rh_clock_window_series_of_coeff; rh_clock_window_series_coeff]);;

let rh_clock_window_credit_agree_tac =
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST
   [GEN_TAC THEN DISCH_TAC THEN REFL_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_AGREE_MUL THEN CONJ_TAC;
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_AGREE_ADD THEN CONJ_TAC;
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_AGREE_NEG;
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_AGREE_CUT;
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_AGREE_EXPO THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_ITERATE = prove
 (`!(r:R sring) (c:C->bool) t u (X:A->bool) TT TT'.
        (!x. x IN X ==> TT x = TT' x)
        ==> !n. (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                     ==> FST(rh_clock_window_iterate r c t u TT n) s =
                         FST(rh_clock_window_iterate r c t u TT' n) s) /\
                (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                     ==> SND(rh_clock_window_iterate r c t u TT n) s =
                         SND(rh_clock_window_iterate r c t u TT' n) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[rh_clock_window_iterate]; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[rh_clock_window_iterate; LET_DEF; LET_END_DEF; RH_CLOCK_WINDOW_SERIES; sring_sub] THEN
  rh_clock_window_credit_agree_tac);;

let RH_CLOCK_WINDOW_CREDIT_AGREE_WINDOW = prove
 (`!(r:R sring) (c:C->bool) t a b (X:A->bool) TT TT'.
        (!x. x IN X ==> TT x = TT' x)
        ==> (!u s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                   ==> rh_clock_window_fast r c t u TT s =
                       rh_clock_window_fast r c t u TT' s) /\
            (!u s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                   ==> rh_clock_window_slow r c t u TT s =
                       rh_clock_window_slow r c t u TT' s) /\
            (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
                 ==> rh_clock_window_window r c t a b TT s =
                     rh_clock_window_window r c t a b TT' s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_fast; rh_clock_window_slow; rh_clock_window_series_of_coeff;
     rh_clock_window_series_coeff; RH_CLOCK_WINDOW_CREDIT_AGREE_ITERATE];
    STRIP_TAC THEN REWRITE_TAC[rh_clock_window_window; RH_CLOCK_WINDOW_SERIES] THEN
    rh_clock_window_credit_agree_tac THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY = prove
 (`rh_clock_window_mset_card (rh_clock_window_mset_empty:A->num) = 0`,
  ASM_SIMP_TAC[rh_clock_window_mset_card; rh_clock_window_mset_empty; EMPTY_GSPEC; NSUM_CLAUSES]);;

let RH_CLOCK_WINDOW_CREDIT_CARD_MAP = prove
 (`!(sg:B->A) s.
        rh_clock_window_multiset s
        ==> rh_clock_window_mset_card (rh_clock_window_mset_map sg s) =
            rh_clock_window_mset_card s`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_MSET_INDUCT; RH_CLOCK_WINDOW_MSET_MAP_EMPTY;
    RH_CLOCK_WINDOW_MSET_MAP_CONS; RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA;
    RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY; RH_CLOCK_WINDOW_MULTISET_CLAUSES]);;

let RH_CLOCK_WINDOW_CREDIT_PULL_OPS = prove
 (`!(r:R sring) (sg:B->A) f g.
        rh_clock_window_series_pull sg (rh_clock_window_series_add r f g) =
        rh_clock_window_series_add r (rh_clock_window_series_pull sg f)
                                     (rh_clock_window_series_pull sg g) /\
        rh_clock_window_series_pull sg (rh_clock_window_series_neg r f) =
        rh_clock_window_series_neg r (rh_clock_window_series_pull sg f)`,
  ASM_SMT_TAC[FUN_EQ_THM; rh_clock_window_series_pull; rh_clock_window_series_add;
    rh_clock_window_series_neg; RH_CLOCK_WINDOW_MULTISET_CLAUSES]);;

let RH_CLOCK_WINDOW_PULL_CUT = prove
 (`!(r:R sring) (c:C->bool) side t u n (sg:B->A) (f:(A->num)->C->C->R).
        rh_clock_window_series_pull sg (rh_clock_window_cut r c side t u n f) =
        rh_clock_window_cut r c side t u n (rh_clock_window_series_pull sg f)`,
  ASM_SIMP_TAC[rh_clock_window_series_pull; rh_clock_window_cut;
    rh_clock_window_series_of_coeff; rh_clock_window_series_coeff; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_CREDIT_CARD_MAP]);;

let RH_CLOCK_WINDOW_CREDIT_PULL_SRING = prove
 (`!(r:R sring) (c:C->bool) (sg:B->A).
        (!f g. f IN sring_carrier
                      (rh_clock_window_series (rh_clock_matrix_sring r c)) /\
               g IN sring_carrier
                      (rh_clock_window_series (rh_clock_matrix_sring r c))
               ==> rh_clock_window_series_pull sg
                     (sring_mul (rh_clock_window_series
                                   (rh_clock_matrix_sring r c)) f g) =
                   sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                     (rh_clock_window_series_pull sg f)
                     (rh_clock_window_series_pull sg g)) /\
        (!f g. rh_clock_window_series_pull sg
                 (sring_sub (rh_clock_window_series
                               (rh_clock_matrix_sring r c)) f g) =
               sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                 (rh_clock_window_series_pull sg f)
                 (rh_clock_window_series_pull sg g)) /\
        rh_clock_window_series_pull sg
          (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))) =
        sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES; sring_sub; RH_CLOCK_WINDOW_CREDIT_PULL_OPS;
    RH_CLOCK_WINDOW_SERIES_PULL_ONE; RH_CLOCK_WINDOW_SERIES_PULL_MUL]);;

let RH_CLOCK_WINDOW_PULL_ITERATE = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) (sg:B->A) n.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_pull sg
              (FST(rh_clock_window_iterate r c t u TT n)) =
            FST(rh_clock_window_iterate r c t u (TT o sg) n) /\
            rh_clock_window_series_pull sg
              (SND(rh_clock_window_iterate r c t u TT n)) =
            SND(rh_clock_window_iterate r c t u (TT o sg) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_clock_matrix_sring (r:R sring) (c:C->bool)`;
                 `TT:A->C->C->R`; `sg:B->A`]
         RH_CLOCK_WINDOW_SERIES_PULL_EXPO) THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_SRING] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_ITERATE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `rh_clock_window_series_expo (rh_clock_matrix_sring r c) (TT:A->C->C->R) IN
    sring_carrier (rh_clock_window_series (rh_clock_matrix_sring r c))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!side f. f IN sring_carrier
                    (rh_clock_window_series (rh_clock_matrix_sring r c))
             ==> rh_clock_window_cut (r:R sring) (c:C->bool) side t u 0
                   (f:(A->num)->C->C->R) IN
                 sring_carrier
                   (rh_clock_window_series (rh_clock_matrix_sring r c))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_CUT_ADDITIVE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_CREDIT_PULL_SRING) THEN
  STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[rh_clock_window_iterate]; ALL_TAC] THEN
  ASM_SMT_TAC[rh_clock_window_iterate; SRING_MUL; SRING_SUB; RH_CLOCK_WINDOW_PULL_CUT]);;

let RH_CLOCK_WINDOW_PULL_FAST = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) (sg:B->A).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_pull sg (rh_clock_window_fast r c t u TT) =
            rh_clock_window_fast r c t u (TT o sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `s:B->num` THEN
  REWRITE_TAC[rh_clock_window_fast; rh_clock_window_series_of_coeff;
              rh_clock_window_series_coeff] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_PULL_ITERATE; rh_clock_window_series_pull;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_CREDIT_CARD_MAP]);;

let RH_CLOCK_WINDOW_PULL_SLOW = prove
 (`!(r:R sring) (c:C->bool) t u (TT:A->C->C->R) (sg:B->A).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_pull sg (rh_clock_window_slow r c t u TT) =
            rh_clock_window_slow r c t u (TT o sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `s:B->num` THEN
  REWRITE_TAC[rh_clock_window_slow; rh_clock_window_series_of_coeff;
              rh_clock_window_series_coeff] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_PULL_ITERATE; rh_clock_window_series_pull;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_CREDIT_CARD_MAP]);;

let RH_CLOCK_WINDOW_PULL_WINDOW = prove
 (`!(r:R sring) (c:C->bool) t a b (TT:A->C->C->R) (sg:B->A).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> rh_clock_window_series_pull sg
              (rh_clock_window_window r c t a b TT) =
            rh_clock_window_window r c t a b (TT o sg)`,
  ASM_SMT_TAC[RH_CLOCK_MATRIX_SRING; RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    RH_CLOCK_WINDOW_CREDIT_PULL_SRING; rh_clock_window_window; SRING_MUL; RH_CLOCK_WINDOW_PULL_FAST;
    RH_CLOCK_WINDOW_PULL_SLOW; RH_CLOCK_WINDOW_SERIES_PULL_EXPO]);;

(* ------------------------------------------------------------------------- *)
(* Path credits.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_path_grade = new_definition
 `rh_clock_window_path_grade (gr:num->num->(C->C->R)->bool) (d:num#num) =
    gr (FST d) (SND d)`;;

let RH_CLOCK_WINDOW_CREDIT_OF_NUM_MUL = prove
 (`!(r:R sring) (G:R->bool) y n.
        G SUBSET sring_carrier r /\ sring_0 r IN G /\
        (!x y. x IN G /\ y IN G ==> sring_add r x y IN G) /\ y IN G
        ==> sring_mul r (sring_of_num r n) y IN G`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[sring_of_num; SRING_MUL_LZERO; SRING_ADD_RDISTRIB; SRING_OF_NUM;
    SRING_1; SRING_MUL_LID]);;

let RH_CLOCK_WINDOW_CREDIT_POT = prove
 (`!(r:R sring) (c:C->bool) gr.
        FINITE c /\ rh_clock_pot r c gr
        ==> (!d h. gr d h SUBSET sring_carrier (rh_clock_matrix_sring r c)) /\
            (!d h. sring_0 (rh_clock_matrix_sring r c) IN gr d h) /\
            (!d h x y. x IN gr d h /\ y IN gr d h
                       ==> sring_add (rh_clock_matrix_sring r c) x y IN
                           gr d h) /\
            (!d h x. x IN gr d h
                     ==> sring_neg (rh_clock_matrix_sring r c) x IN gr d h) /\
            (!d h x y. x IN gr d h /\ y IN gr d h
                       ==> sring_sub (rh_clock_matrix_sring r c) x y IN
                           gr d h) /\
            (!d e h g. d <= e /\ g <= h ==> gr d h SUBSET gr e g) /\
            sring_1 (rh_clock_matrix_sring r c) IN gr 0 0 /\
            (!d e h g x y. x IN gr d h /\ y IN gr e g
                           ==> sring_mul (rh_clock_matrix_sring r c) x y IN
                               gr (d + e) (h + g)) /\
            (!d h p x. x IN gr d h ==> rh_clock_mask r c p x IN gr d h)`,
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_SRING; rh_clock_pot; sring_sub]);;

let RH_CLOCK_WINDOW_CREDIT_MSET_SPLIT = prove
 (`!s t:A->num.
        rh_clock_window_mset_le t s
        ==> s = (\x. t x + rh_clock_window_mset_sub s t x)`,
  REWRITE_TAC[rh_clock_window_mset_le; rh_clock_window_mset_sub; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ARITH_TAC);;

let rh_clock_window_score_hom = new_definition
 `rh_clock_window_score_hom (X:A->bool) (sc:(A->num)->num) <=>
    sc rh_clock_window_mset_empty = 0 /\
    (!s t. rh_clock_window_multiset s /\ rh_clock_window_multiset t /\
           (!x. ~(s x = 0) ==> x IN X) /\ (!x. ~(t x = 0) ==> x IN X)
           ==> sc (\x. s x + t x) = sc s + sc t)`;;

let rh_clock_window_scored = new_definition
 `rh_clock_window_scored (X:A->bool) (gr:num->num->(C->C->R)->bool)
                         (sc:(A->num)->num) (d:num#num)
                         (f:(A->num)->C->C->R) <=>
    !s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
        ==> rh_clock_window_series_coeff s f IN
            rh_clock_window_path_grade gr
              (rh_clock_window_mset_card s + FST d,sc s + SND d)`;;

let RH_CLOCK_WINDOW_SCORE_HOM_ZERO = prove
 (`!X:A->bool. rh_clock_window_score_hom X (\s. 0)`,
  REWRITE_TAC[rh_clock_window_score_hom; ADD_CLAUSES]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_MUL = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc d e f g.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        rh_clock_window_scored X gr sc d f /\
        rh_clock_window_scored X gr sc e g
        ==> rh_clock_window_scored X gr sc (FST d + FST e,SND d + SND e)
              (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
                 f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_CREDIT_POT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_clock_window_scored (X:A->bool)
                 (gr:num->num->(C->C->R)->bool) sc e (g:(A->num)->C->C->R)` THEN
  UNDISCH_TAC `rh_clock_window_scored (X:A->bool)
                 (gr:num->num->(C->C->R)->bool) sc d (f:(A->num)->C->C->R)` THEN
  REWRITE_TAC[rh_clock_window_scored; rh_clock_window_path_grade] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `s:A->num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_MUL] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`rh_clock_matrix_sring (r:R sring) (c:C->bool)`;
    `\x:C->C->R. x IN gr (rh_clock_window_mset_card (s:A->num) +
                          (FST(d:num#num) + FST(e:num#num)))
                         ((sc:(A->num)->num) s + (SND d + SND e))`]
   SRING_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `t:A->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_clock_window_mset_card (s:A->num) =
    rh_clock_window_mset_card t +
    rh_clock_window_mset_card (rh_clock_window_mset_sub s t) /\
    (sc:(A->num)->num) s = sc t + sc (rh_clock_window_mset_sub s t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_NEWTON_CARD_SUB; rh_clock_window_score_hom;
     RH_CLOCK_WINDOW_CREDIT_MSET_SPLIT; RH_CLOCK_WINDOW_MSET_LE_MULTISET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_mset_card (s:A->num) + (FST(d:num#num) + FST(e:num#num)) =
    (rh_clock_window_mset_card t + FST d) +
    (rh_clock_window_mset_card (rh_clock_window_mset_sub s t) + FST e) /\
    (sc:(A->num)->num) s + (SND d + SND e) =
    (sc t + SND d) + (sc (rh_clock_window_mset_sub s t) + SND e)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[rh_clock_window_mset_sub] THEN ARITH_TAC;
      ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_OF_NUM_MUL; rh_clock_window_mset_le;
    rh_clock_window_mset_sub; RH_CLOCK_WINDOW_MSET_LE_MULTISET]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_SUB = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc d f g.
        FINITE c /\ rh_clock_pot r c gr /\
        rh_clock_window_scored X gr sc d f /\
        rh_clock_window_scored X gr sc d g
        ==> rh_clock_window_scored X gr sc d
              (sring_sub (rh_clock_window_series (rh_clock_matrix_sring r c))
                 f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_CREDIT_POT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pot") THEN
  UNDISCH_TAC `rh_clock_window_scored (X:A->bool)
                 (gr:num->num->(C->C->R)->bool) sc d (g:(A->num)->C->C->R)` THEN
  UNDISCH_TAC `rh_clock_window_scored (X:A->bool)
                 (gr:num->num->(C->C->R)->bool) sc d (f:(A->num)->C->C->R)` THEN
  REWRITE_TAC[rh_clock_window_scored; rh_clock_window_path_grade;
              rh_clock_window_series_coeff] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `s:A->num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_SERIES; sring_sub; rh_clock_window_series_add;
    rh_clock_window_series_neg] THEN
  ASM_SMT_TAC[]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_ONE = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc
        ==> rh_clock_window_scored X gr sc (0,0)
              (sring_1 (rh_clock_window_series (rh_clock_matrix_sring r c)))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_POT; rh_clock_window_scored; rh_clock_window_path_grade;
    RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_ONE; RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY;
    rh_clock_window_score_hom]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_CONST = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc d1 d2 x.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        x IN gr d1 d2
        ==> rh_clock_window_scored X gr sc (d1,d2)
              (rh_clock_window_series_const (rh_clock_matrix_sring r c) x)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_POT; rh_clock_window_scored; rh_clock_window_path_grade;
    RH_CLOCK_WINDOW_SERIES_COEFF_CONST; RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY;
      rh_clock_window_score_hom]);;

let RH_CLOCK_WINDOW_CREDIT_OF_LIST = prove
 (`rh_clock_window_mset_of_list ([]:A list) = rh_clock_window_mset_empty /\
   (!(h:A) t. rh_clock_window_mset_of_list (CONS h t) =
              (\x. rh_clock_window_mset_cons h rh_clock_window_mset_empty x +
                   rh_clock_window_mset_of_list t x)) /\
   (!s:A->num. rh_clock_window_multiset s
               ==> rh_clock_window_mset_of_list
                     (rh_clock_window_mset_to_list s) = s)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_window_mset_of_list; rh_clock_window_mset_empty;
                RH_CLOCK_WINDOW_COUNT_CLAUSES];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_clock_window_mset_of_list; rh_clock_window_mset_cons;
                rh_clock_window_mset_empty; RH_CLOCK_WINDOW_COUNT_CLAUSES;
                FUN_EQ_THM] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[rh_clock_window_mset_of_list; FUN_EQ_THM; RH_CLOCK_WINDOW_MSET_TO_LIST]]);;

let RH_CLOCK_WINDOW_CREDIT_EXPO_LIST = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X
             ==> TT x IN gr 1 (sc (rh_clock_window_mset_cons x
                                     rh_clock_window_mset_empty)))
        ==> !l. ALL (\x. x IN X) l
                ==> ITLIST (sring_mul (rh_clock_matrix_sring r c)) (MAP TT l)
                      (sring_1 (rh_clock_matrix_sring r c)) IN
                    gr (rh_clock_window_mset_card
                          (rh_clock_window_mset_of_list l))
                       (sc (rh_clock_window_mset_of_list l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_CREDIT_POT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pot") THEN
  UNDISCH_TAC `rh_clock_window_score_hom (X:A->bool) sc` THEN
  REWRITE_TAC[rh_clock_window_score_hom] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sadd")) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; ITLIST] THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_OF_LIST; RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_CREDIT_OF_LIST] THEN
  SUBGOAL_THEN
   `rh_clock_window_multiset
      (rh_clock_window_mset_cons (h:A) rh_clock_window_mset_empty) /\
    rh_clock_window_multiset (rh_clock_window_mset_of_list (t:A list)) /\
    (!x. ~(rh_clock_window_mset_cons h rh_clock_window_mset_empty x = 0)
         ==> x IN X) /\
    (!x. ~(rh_clock_window_mset_of_list t x = 0) ==> x IN X)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_MSET_OF_LIST] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rh_clock_window_mset_cons; rh_clock_window_mset_empty] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[rh_clock_window_mset_of_list; RH_CLOCK_WINDOW_COUNT_MEM; ALL_MEM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_clock_window_mset_cons (h:A) rh_clock_window_mset_empty`;
                 `rh_clock_window_mset_of_list (t:A list)`]
         RH_CLOCK_WINDOW_SLOPE_CARD_ADD_LEMMA) THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY]);;

let RH_CLOCK_WINDOW_SCORED_EXPO = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X
             ==> TT x IN gr 1 (sc (rh_clock_window_mset_cons x
                                     rh_clock_window_mset_empty)))
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_EXPO_LIST; rh_clock_window_scored; rh_clock_window_path_grade;
    RH_CLOCK_WINDOW_SERIES_COEFF_EXPO; RH_CLOCK_WINDOW_CREDIT_OF_LIST; ALL_MEM;
    RH_CLOCK_WINDOW_CREDIT_TO_LIST_SUPP]);;

let RH_CLOCK_WINDOW_SCORED_CUT = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc d side t u n
    (f:(A->num)->C->C->R).
        rh_clock_pot r c gr /\ rh_clock_window_scored X gr sc d f
        ==> rh_clock_window_scored X gr sc d
              (rh_clock_window_cut r c side t u n f)`,
  ASM_SMT_TAC[rh_clock_window_scored; rh_clock_window_path_grade; RH_CLOCK_WINDOW_COEFF_CUT;
    rh_clock_pot]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0 = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc d.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc
        ==> (!f g. rh_clock_window_scored X gr sc (0,0) f /\
                   rh_clock_window_scored X gr sc d g
                   ==> rh_clock_window_scored X gr sc d
                         (sring_mul (rh_clock_window_series
                                       (rh_clock_matrix_sring r c)) f g)) /\
            (!f g. rh_clock_window_scored X gr sc d f /\
                   rh_clock_window_scored X gr sc (0,0) g
                   ==> rh_clock_window_scored X gr sc d
                         (sring_mul (rh_clock_window_series
                                       (rh_clock_matrix_sring r c)) f g))`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_MUL]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_ITERATE = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t u (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> !n. rh_clock_window_scored X gr sc (0,0)
                  (FST(rh_clock_window_iterate r c t u TT n)) /\
                rh_clock_window_scored X gr sc (0,0)
                  (SND(rh_clock_window_iterate r c t u TT n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `X:A->bool`;
                 `gr:num->num->(C->C->R)->bool`; `sc:(A->num)->num`;
                 `(0,0)`] RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[rh_clock_window_iterate; RH_CLOCK_WINDOW_CREDIT_SCORED_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_clock_window_iterate; LET_DEF; LET_END_DEF] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!side n f. rh_clock_window_scored (X:A->bool) gr sc (0,0) f
               ==> rh_clock_window_scored X gr sc (0,0)
                     (sring_sub (rh_clock_window_series
                                   (rh_clock_matrix_sring (r:R sring) c))
                        (sring_1 (rh_clock_window_series
                                    (rh_clock_matrix_sring r c)))
                        (rh_clock_window_cut r (c:C->bool) side t u n f))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_SCORED_SUB THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_ONE; rh_clock_window_scored;
      rh_clock_window_path_grade; RH_CLOCK_WINDOW_COEFF_CUT; rh_clock_pot];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_SUB; RH_CLOCK_WINDOW_CREDIT_SCORED_ONE]);;

let RH_CLOCK_WINDOW_SCORED_FAST = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t u (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_fast r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_ITERATE; rh_clock_window_scored;
    rh_clock_window_fast; rh_clock_window_series_of_coeff;
    rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_SCORED_SLOW = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t u (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_slow r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_ITERATE; rh_clock_window_scored;
    rh_clock_window_slow; rh_clock_window_series_of_coeff;
    rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_SCORED_FAST_FACTOR = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t u (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_fast_factor r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0; rh_clock_window_fast_factor;
    RH_CLOCK_WINDOW_SCORED_SLOW]);;

let RH_CLOCK_WINDOW_SCORED_SLOW_FACTOR = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t u (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_slow_factor r c t u TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0; rh_clock_window_slow_factor;
    RH_CLOCK_WINDOW_SCORED_FAST]);;

let RH_CLOCK_WINDOW_SCORED_WINDOW = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t a b (TT:A->C->C->R).
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)
        ==> rh_clock_window_scored X gr sc (0,0)
              (rh_clock_window_window r c t a b TT)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0; rh_clock_window_window;
    RH_CLOCK_WINDOW_SCORED_FAST; RH_CLOCK_WINDOW_SCORED_SLOW]);;

let RH_CLOCK_WINDOW_CREDIT_SCORED_TRANSFER = prove
 (`!(X:A->bool) (gr:num->num->(C->C->R)->bool) sc d f f'.
        (!s. rh_clock_window_multiset s /\ (!x. ~(s x = 0) ==> x IN X)
             ==> f s = f' s) /\
        rh_clock_window_scored X gr sc d f'
        ==> rh_clock_window_scored X gr sc d f`,
  ASM_SIMP_TAC[rh_clock_window_scored; rh_clock_window_series_coeff]);;

let RH_CLOCK_WINDOW_CREDIT_RESTRICT = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) TT.
        FINITE c /\ (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        (!x y. x IN X /\ y IN X
               ==> sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
                   sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x))
        ==> (!x. (if x IN X then TT x else sring_0 (rh_clock_matrix_sring r c))
                 IN rh_clock_matrix r c) /\
            (!x y. sring_mul (rh_clock_matrix_sring r c)
                     (if x IN X then TT x else sring_0 (rh_clock_matrix_sring r c))
                     (if y IN X then TT y else sring_0 (rh_clock_matrix_sring r c)) =
                   sring_mul (rh_clock_matrix_sring r c)
                     (if y IN X then TT y else sring_0 (rh_clock_matrix_sring r c))
                     (if x IN X then TT x else sring_0 (rh_clock_matrix_sring r c)))`,
  ASM_SMT_TAC[RH_CLOCK_MATRIX_SRING; SRING_0; SRING_MUL_LZERO; SRING_MUL_RZERO]);;

let RH_CLOCK_WINDOW_SCORED_SLOT = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t a b m (TT:A->C->C->R) x.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. x IN X ==> TT x IN rh_clock_matrix r c) /\
        (!x y. x IN X /\ y IN X
               ==> sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
                   sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x)) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT) /\
        a <= b /\ x IN X /\
        (rh_clock_mask r c (\i j. a <= t i - t j) (TT x) IN gr 1 m \/
         rh_clock_mask r c (\i j. t i - t j < b) (TT x) IN gr 1 m)
        ==> rh_clock_window_scored X gr sc (1,m)
              (rh_clock_window_series_d x (rh_clock_window_window r c t a b TT))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `TR = \y. if y IN X then (TT:A->C->C->R) y
                       else sring_0 (rh_clock_matrix_sring (r:R sring) (c:C->bool))` THEN
  SUBGOAL_THEN
   `(!y. y IN X ==> (TR:A->C->C->R) y = TT y) /\
    (!y. TR y IN rh_clock_matrix r c) /\
    (!y z. sring_mul (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TR y) (TR z) = sring_mul (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TR z) (TR y))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "TR" THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_RESTRICT]; ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_SCORED_TRANSFER THEN
  EXISTS_TAC `rh_clock_window_series_d (x:A)
                (rh_clock_window_window r c t a b (TR:A->C->C->R))` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_clock_window_series_d] THEN
    MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                   `X:A->bool`; `TT:A->C->C->R`; `TR:A->C->C->R`]
           RH_CLOCK_WINDOW_CREDIT_AGREE_WINDOW) THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; rh_clock_window_mset_cons];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_scored (X:A->bool) gr sc (0,0)
      (rh_clock_window_series_expo (rh_clock_matrix_sring (r:R sring) (c:C->bool)) (TR:A->C->C->R))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_TRANSFER; RH_CLOCK_WINDOW_CREDIT_AGREE_EXPO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `X:A->bool`;
                 `gr:num->num->(C->C->R)->bool`; `sc:(A->num)->num`;
                 `(1,m):num#num`] RH_CLOCK_WINDOW_CREDIT_SCORED_MUL0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ml") (LABEL_TAC "mr")) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_D_WINDOW_FAST] THEN
    SUBGOAL_THEN
     `!u. a <= u
          ==> rh_clock_window_scored (X:A->bool) gr sc (1,m)
                (rh_clock_window_x r c t u (TR:A->C->C->R) ((TT:A->C->C->R) (x:A)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RH_CLOCK_WINDOW_X_MASK] THEN
      ASM_SMT_TAC[RH_CLOCK_WINDOW_X_APPLY; RH_CLOCK_WINDOW_SCORED_CUT; RH_CLOCK_WINDOW_SCORED_SLOW;
        RH_CLOCK_WINDOW_SCORED_SLOW_FACTOR; RH_CLOCK_WINDOW_CREDIT_SCORED_CONST];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_SUB; RH_CLOCK_WINDOW_SCORED_WINDOW; REAL_LE_REFL];
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_D_WINDOW_SLOW] THEN
    SUBGOAL_THEN
     `!u. u <= b
          ==> rh_clock_window_scored (X:A->bool) gr sc (1,m)
                (rh_clock_window_y r c t u (TR:A->C->C->R) ((TT:A->C->C->R) (x:A)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM RH_CLOCK_WINDOW_Y_MASK] THEN
      ASM_SMT_TAC[RH_CLOCK_WINDOW_Y_APPLY; RH_CLOCK_WINDOW_SCORED_CUT;
        RH_CLOCK_WINDOW_SCORED_FAST_FACTOR; RH_CLOCK_WINDOW_SCORED_FAST;
          RH_CLOCK_WINDOW_CREDIT_SCORED_CONST];
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_SCORED_SUB; RH_CLOCK_WINDOW_SCORED_WINDOW; REAL_LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Application in a window test.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_CREDIT_ITER = prove
 (`!n (x:A) s.
        ITER n (rh_clock_window_mset_cons x) s =
        (\y. if y = x then s y + n else s y)`,
  INDUCT_TAC THEN ASM_SMT_TAC[ITER; rh_clock_window_mset_cons]);;

let RH_CLOCK_WINDOW_CREDIT_ITER_FACTS = prove
 (`!n (x:A) s.
        rh_clock_window_multiset s
        ==> rh_clock_window_multiset (ITER n (rh_clock_window_mset_cons x) s) /\
            rh_clock_window_mset_card (ITER n (rh_clock_window_mset_cons x) s) =
            rh_clock_window_mset_card s + n`,
  INDUCT_TAC THEN ASM_SMT_TAC[ITER; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA]);;

let RH_CLOCK_WINDOW_CREDIT_ITER_SUPP = prove
 (`!n (x:A) s X.
        x IN X /\ (!y. ~(s y = 0) ==> y IN X)
        ==> !y. ~(ITER n (rh_clock_window_mset_cons x) s y = 0) ==> y IN X`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_ITER]);;

let RH_CLOCK_WINDOW_CREDIT_ITER_CONS = prove
 (`!n (x:A) y s.
        rh_clock_window_mset_cons y (ITER n (rh_clock_window_mset_cons x) s) =
        ITER n (rh_clock_window_mset_cons x) (rh_clock_window_mset_cons y s)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_CREDIT_ITER; rh_clock_window_mset_cons; FUN_EQ_THM]);;

let RH_CLOCK_WINDOW_CREDIT_CONS_ADD = prove
 (`!(x:A) s. rh_clock_window_mset_cons x s =
             (\z. rh_clock_window_mset_cons x rh_clock_window_mset_empty z + s z)`,
  REWRITE_TAC[rh_clock_window_mset_cons; rh_clock_window_mset_empty;
              FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_CREDIT_MAP_ITER = prove
 (`!n (sg:B->A) x s.
        rh_clock_window_multiset s
        ==> rh_clock_window_mset_map sg (ITER n (rh_clock_window_mset_cons x) s) =
            ITER n (rh_clock_window_mset_cons (sg x))
                   (rh_clock_window_mset_map sg s)`,
  INDUCT_TAC THEN ASM_SMT_TAC[ITER; RH_CLOCK_WINDOW_MSET_MAP_CONS;
    RH_CLOCK_WINDOW_CREDIT_ITER_FACTS]);;

let RH_CLOCK_WINDOW_CREDIT_MAP_SUPP = prove
 (`!(sg:B->A) s y.
        ~(rh_clock_window_mset_map sg s y = 0)
        ==> ?x. ~(s x = 0) /\ sg x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_mset_map] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `{x:B | ~(s x = 0) /\ sg x = (y:A)} = {}` SUBST1_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[NSUM_CLAUSES]]);;

let RH_CLOCK_WINDOW_CREDIT_SCC = prove
 (`!X:B#num->bool.
        rh_clock_window_score_hom X
          (\s. nsum {p | ~(s p = 0)} (\p. s p * SND p)) /\
        (!p. (\s:B#num->num. nsum {p | ~(s p = 0)} (\p. s p * SND p))
               (rh_clock_window_mset_cons p rh_clock_window_mset_empty) =
             SND p)`,
  GEN_TAC THEN REWRITE_TAC[rh_clock_window_score_hom] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_window_mset_empty; EMPTY_GSPEC; NSUM_CLAUSES];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_clock_window_multiset] THEN STRIP_TAC THEN
    SUBGOAL_THEN `{p:B#num | ~(s p + t p = 0)} =
                  {p | ~(s p = 0)} UNION {p | ~(t p = 0)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_ADD_DISTRIB; NSUM_ADD; FINITE_UNION] THEN
    BINOP_TAC THEN ASM_SMT_TAC[NSUM_SUPERSET];
    GEN_TAC THEN REWRITE_TAC[rh_clock_window_mset_cons;
                             rh_clock_window_mset_empty] THEN
    SUBGOAL_THEN `{q:B#num | ~((if q = p then 0 + 1 else 0) = 0)} = {p}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[NSUM_SING] THEN ARITH_TAC]]);;

let RH_CLOCK_WINDOW_CREDIT_FULL_AUX = prove
 (`!(r:R sring) (c:C->bool) (X:A->bool) gr sc t a b m (TT:A->C->C->R)
    low lo mid hi.
        FINITE c /\ rh_clock_pot r c gr /\ rh_clock_window_score_hom X sc /\
        (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. sring_mul (rh_clock_matrix_sring r c) (TT x) (TT y) =
               sring_mul (rh_clock_matrix_sring r c) (TT y) (TT x)) /\
        rh_clock_window_scored X gr sc (0,0)
          (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT) /\
        a <= b /\ low IN X /\ lo IN X /\ mid IN X /\ hi IN X /\
        rh_clock_matrix_add r c (rh_clock_matrix_add r c (TT lo) (TT mid))
          (TT hi) = TT low /\
        rh_clock_mask r c (\i j. a <= t i - t j) (TT lo) IN gr 1 m /\
        sc (rh_clock_window_mset_cons mid rh_clock_window_mset_empty) = 1 /\
        rh_clock_mask r c (\i j. t i - t j < b) (TT hi) IN gr 1 m
        ==> !n s. rh_clock_window_multiset s /\
                  (!x. ~(s x = 0) ==> x IN X) /\ m <= n + sc s
                  ==> rh_clock_window_series_coeff
                        (ITER n (rh_clock_window_mset_cons low) s)
                        (rh_clock_window_window r c t a b TT) IN
                      gr (n + rh_clock_window_mset_card s) m`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rh_clock_window_scored (X:A->bool) gr sc (0,0)
      (rh_clock_window_window r c t a b (TT:A->C->C->R))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_SCORED_WINDOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_scored (X:A->bool) gr sc (1,m)
      (rh_clock_window_series_d lo
        (rh_clock_window_window r c t a b (TT:A->C->C->R))) /\
    rh_clock_window_scored (X:A->bool) gr sc (1,m)
      (rh_clock_window_series_d hi
        (rh_clock_window_window r c t a b (TT:A->C->C->R)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_SCORED_SLOT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_pot]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `rh_clock_window_scored (X:A->bool) gr sc (0,0)
                   (rh_clock_window_window r c t a b (TT:A->C->C->R))` THEN
    REWRITE_TAC[rh_clock_window_scored; rh_clock_window_path_grade;
                ADD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(s:(C->C->R)->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->num` THEN STRIP_TAC THEN REWRITE_TAC[ITER] THEN
  SUBGOAL_THEN
   `rh_clock_window_multiset (ITER n (rh_clock_window_mset_cons low) s) /\
    rh_clock_window_mset_card (ITER n (rh_clock_window_mset_cons low) s) =
    rh_clock_window_mset_card (s:A->num) + n /\
    (!y. ~(ITER n (rh_clock_window_mset_cons low) s y = 0) ==> y IN X)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_ITER_FACTS] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_CREDIT_ITER_SUPP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                 `TT:A->C->C->R`;
                 `ITER n (rh_clock_window_mset_cons low) (s:A->num)`]
         RH_CLOCK_WINDOW_WINDOW_MULTILINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(C->C->R)->(C->C->R)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))) THEN
  SUBGOAL_THEN
   `rh_clock_window_series_coeff
      (rh_clock_window_mset_cons low
        (ITER n (rh_clock_window_mset_cons low) (s:A->num)))
      (rh_clock_window_window r c t a b (TT:A->C->C->R)) =
    rh_clock_matrix_add r c
      (rh_clock_matrix_add r c
        (rh_clock_window_series_coeff
           (rh_clock_window_mset_cons lo
              (ITER n (rh_clock_window_mset_cons low) s))
           (rh_clock_window_window r c t a b TT))
        (rh_clock_window_series_coeff
           (rh_clock_window_mset_cons mid
              (ITER n (rh_clock_window_mset_cons low) s))
           (rh_clock_window_window r c t a b TT)))
      (rh_clock_window_series_coeff
         (rh_clock_window_mset_cons hi
            (ITER n (rh_clock_window_mset_cons low) s))
         (rh_clock_window_window r c t a b TT))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_OPS_IN];
    ALL_TAC] THEN
  REMOVE_THEN "h" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!d h x y. x IN (gr:num->num->(C->C->R)->bool) d h /\ y IN gr d h
              ==> rh_clock_matrix_add (r:R sring) (c:C->bool) x y IN gr d h`
  (LABEL_TAC "add") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:(A->num)->C->C->R.
        rh_clock_window_scored (X:A->bool) (gr:num->num->(C->C->R)->bool)
          sc (1,m) f
        ==> rh_clock_window_series_coeff
              (ITER n (rh_clock_window_mset_cons low) s) f IN
            gr (SUC n + rh_clock_window_mset_card (s:A->num)) m`
  (LABEL_TAC "side") THENL
   [GEN_TAC THEN REWRITE_TAC[rh_clock_window_scored; rh_clock_window_path_grade] THEN
    DISCH_THEN(MP_TAC o SPEC `ITER n (rh_clock_window_mset_cons low) (s:A->num)`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(s:(C->C->R)->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC;
    ALL_TAC] THENL
   [ASM_SMT_TAC[rh_clock_window_series_coeff; rh_clock_window_series_d];
    REWRITE_TAC[RH_CLOCK_WINDOW_CREDIT_ITER_CONS] THEN
    SUBGOAL_THEN
     `(sc:(A->num)->num) (rh_clock_window_mset_cons mid s) = 1 + sc s`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[RH_CLOCK_WINDOW_CREDIT_CONS_ADD] THEN
      UNDISCH_TAC `rh_clock_window_score_hom (X:A->bool) sc` THEN
      REWRITE_TAC[rh_clock_window_score_hom] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`rh_clock_window_mset_cons (mid:A) rh_clock_window_mset_empty`;
        `s:A->num`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SIMP_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; rh_clock_window_mset_cons;
          rh_clock_window_mset_empty] THEN
        ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `rh_clock_window_mset_cons (mid:A) s`) THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA;
      rh_clock_window_mset_cons];
    ASM_SMT_TAC[rh_clock_window_series_coeff; rh_clock_window_series_d]]);;

let RH_CLOCK_WINDOW_FULL_CREDIT = prove
 (`!(r:R sring) (c:C->bool) t a b m B (TT:rh_clock_letter->C->C->R) gr
    chunk lo mid hi pool (s:rh_clock_letter->num).
        FINITE c /\ rh_clock_pot r c gr /\
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool /\
        a <= b /\
        rh_clock_window_multiset s /\
        (!x. ~(s x = 0) ==> x IN rh_clock_letters B) /\
        m <= s (rh_clock_letter_low chunk)
        ==> rh_clock_window_series_coeff s
              (rh_clock_window_window r c t a b TT) IN
            gr (rh_clock_window_mset_card s) m`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_test] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sring_carrier (rh_clock_matrix_sring (r:R sring) (c:C->bool)) = rh_clock_matrix r c /\
                sring_mul (rh_clock_matrix_sring (r:R sring) (c:C->bool)) = rh_clock_matrix_mul r c /\
                sring_add (rh_clock_matrix_sring (r:R sring) (c:C->bool)) = rh_clock_matrix_add r c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_CLOCK_MATRIX_SRING]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_letter_low chunk IN rh_clock_letters B`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_letters];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_letters B`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_CREDIT_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    STRIP_TAC] THEN
  ABBREV_TAC `TR = \l. if l IN rh_clock_letters B
                       then (TT:rh_clock_letter->C->C->R) l
                       else sring_0 (rh_clock_matrix_sring (r:R sring) (c:C->bool))` THEN
  SUBGOAL_THEN
   `(!l. l IN rh_clock_letters B ==> (TR:rh_clock_letter->C->C->R) l = TT l) /\
    (!l. TR l IN rh_clock_matrix (r:R sring) (c:C->bool)) /\
    (!l l'. rh_clock_matrix_mul r c (TR l) (TR l') =
            rh_clock_matrix_mul r c (TR l') (TR l))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `rh_clock_window_series_coeff s (rh_clock_window_window r c t a b TT) =
    rh_clock_window_series_coeff s
      (rh_clock_window_window (r:R sring) (c:C->bool) t a b
         (TR:rh_clock_letter->C->C->R))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_series_coeff; RH_CLOCK_WINDOW_CREDIT_AGREE_WINDOW];
    ALL_TAC]) THEN
  (ABBREV_TAC `Xc = {p:(C->C->R)#num | FST p IN gr 1 (SND p) /\ FST p IN pool}` THEN
  ABBREV_TAC `Tc = \p:(C->C->R)#num.
                 if p IN Xc then FST p
                 else sring_0 (rh_clock_matrix_sring (r:R sring) (c:C->bool))` THEN
  ABBREV_TAC `sg = \l. if l IN rh_clock_letters B
                       then ((TT:rh_clock_letter->C->C->R) l,0)
                       else (sring_0 (rh_clock_matrix_sring (r:R sring) (c:C->bool)),0)`) THEN
  (MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `Xc:(C->C->R)#num->bool`;
                 `FST:(C->C->R)#num->C->C->R`] RH_CLOCK_WINDOW_CREDIT_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Xc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN
   `(!p. p IN Xc ==> (Tc:(C->C->R)#num->C->C->R) p = FST p) /\
    (!p. Tc p IN rh_clock_matrix (r:R sring) (c:C->bool)) /\
    (!p q. rh_clock_matrix_mul r c (Tc p) (Tc q) =
           rh_clock_matrix_mul r c (Tc q) (Tc p))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Tc" THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(Tc:(C->C->R)#num->C->C->R) o
                (sg:rh_clock_letter->(C->C->R)#num) = TR`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `l:rh_clock_letter` THEN
    EXPAND_TAC "TR" THEN EXPAND_TAC "sg" THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `((TT:rh_clock_letter->C->C->R) l,0) IN Xc` ASSUME_TAC THENL
       [EXPAND_TAC "Xc" THEN ASM_SIMP_TAC[IN_ELIM_THM];
        ASM_SIMP_TAC[]];
      EXPAND_TAC "Tc" THEN REWRITE_TAC[COND_ID]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                 `Tc:(C->C->R)#num->C->C->R`;
                 `sg:rh_clock_letter->(C->C->R)#num`]
         RH_CLOCK_WINDOW_PULL_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_PULL]) THEN
  (ABBREV_TAC `r0 = \y. if y = rh_clock_letter_low chunk
                       then (s:rh_clock_letter->num) y - m else s y` THEN
  SUBGOAL_THEN `rh_clock_window_multiset (r0:rh_clock_letter->num) /\
                (!y. ~(r0 y = 0) ==> y IN rh_clock_letters B) /\
                s = ITER m (rh_clock_window_mset_cons (rh_clock_letter_low chunk)) r0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(el 5 (CONJUNCTS RH_CLOCK_WINDOW_MULTISET_CLAUSES)) THEN
      EXISTS_TAC `s:rh_clock_letter->num` THEN
      ASM_SMT_TAC[rh_clock_window_mset_le];
      ASM_SMT_TAC[];
      REWRITE_TAC[RH_CLOCK_WINDOW_CREDIT_ITER; FUN_EQ_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `s = ITER m (rh_clock_window_mset_cons
                   (rh_clock_letter_low chunk)) (r0:rh_clock_letter->num)`
                 then SUBST1_TAC th else NO_TAC) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_MAP_ITER; RH_CLOCK_WINDOW_CREDIT_ITER_FACTS]) THEN
  (SUBGOAL_THEN
   `(!l. l IN rh_clock_letters B
         ==> (sg:rh_clock_letter->(C->C->R)#num) l = (TT l,0)) /\
    (!l. l IN rh_clock_letters B ==> sg l IN Xc) /\
    ((lo:C->C->R),0) IN Xc /\ ((mid:C->C->R),1) IN Xc /\ ((hi:C->C->R),0) IN Xc`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN EXPAND_TAC "Xc" THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `Xc:(C->C->R)#num->bool`;
                 `gr:num->num->(C->C->R)->bool`;
                 `\s:(C->C->R)#num->num. nsum {p | ~(s p = 0)} (\p. s p * SND p)`;
                 `t:C->real`; `a:real`; `b:real`; `m:num`;
                 `Tc:(C->C->R)#num->C->C->R`;
                 `(sg:rh_clock_letter->(C->C->R)#num) (rh_clock_letter_low chunk)`;
                 `(lo:C->C->R,0)`; `(mid:C->C->R,1)`; `(hi:C->C->R,0)`]
         RH_CLOCK_WINDOW_CREDIT_FULL_AUX) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_SCC]) THEN
  (ANTS_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_SCORED_EXPO THEN
    ASM_REWRITE_TAC[RH_CLOCK_WINDOW_CREDIT_SCC] THEN
    X_GEN_TAC `p:(C->C->R)#num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(p:(C->C->R)#num) IN Xc` THEN EXPAND_TAC "Xc" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:num`; `rh_clock_window_mset_map (sg:rh_clock_letter->(C->C->R)#num) r0`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_CREDIT_MAP_SUPP];
    ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_CARD_MAP; ADD_SYM]]));;

let RH_CLOCK_WINDOW_TEST_SCORED = prove
 (`!(r:R sring) (c:C->bool) t a b m B (TT:rh_clock_letter->C->C->R) gr
    chunk lo mid hi pool.
        FINITE c /\ rh_clock_pot r c gr /\
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool
        ==> rh_clock_window_scored (rh_clock_letters B) gr (\s. 0) (0,0)
              (rh_clock_window_series_expo (rh_clock_matrix_sring r c) TT)`,
  ASM_SIMP_TAC[rh_clock_window_test; RH_CLOCK_WINDOW_SCORED_EXPO; RH_CLOCK_WINDOW_SCORE_HOM_ZERO]);;
