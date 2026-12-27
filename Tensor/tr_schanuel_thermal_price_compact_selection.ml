(* ========================================================================= *)
(* A simultaneous selection trick with no measures: continuous scores on a   *)
(* compact space of solutions, shifted by a commutative monoid. A spendable  *)
(* continuous function has a point where it is nonnegative                   *)
(* (TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PICK) and where all spendable     *)
(* continuous nonpositive penalties vanish (_SCORE_SYSTEM_SATURATE).         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The commutative monoid is a type A with an operation add:A->A->A       *)
(*    (monoidal add); the zero is neutral add.                               *)
(*  - The space of solutions is a carrier set xs:X->bool (functions on X     *)
(*    matter on xs only); for the topological statements xs is topspace top  *)
(*    for a topology top:(X)topology, continuity of f is                     *)
(*    continuous_map (top,euclideanreal) f and compactness is                *)
(*    compact_space top.                                                     *)
(*  - A score system is the predicate                                        *)
(*      tr_schanuel_thermal_price_score_system add xs shift score            *)
(*    on the data shift:A->X->X and score:(X->real)->bool. Its conditions:   *)
(*    monoidal add; shift maps xs into xs; the shift by the zero is the      *)
(*    identity and shifts compose; score is an additive submonoid of         *)
(*    functions, stable under shifts; every score is nonnegative at some     *)
(*    point of xs. Constants derived from a score system take the data       *)
(*    add xs shift score (or add top shift score).                           *)
(*  - That f is spendable is                                                 *)
(*    tr_schanuel_thermal_price_score_system_score_approx add xs shift score *)
(*    f; its index sets are finite nonempty sets s:num->bool with families   *)
(*    a:num->A. The constant uses only shift and score; it still takes add   *)
(*    (unused, so that every constant derived from a score system takes the  *)
(*    same data).                                                            *)
(*  - The penalties are the set                                              *)
(*    tr_schanuel_thermal_price_score_system_penalties add top shift score,  *)
(*    an additive submonoid of functions                                     *)
(*    (TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PENALTIES).                    *)
(*  - Internal lemmas: TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SUM_IN (finite *)
(*    sums of shifted scores are scores) and                                 *)
(*    TR_SCHANUEL_THERMAL_PRICE_SUM_NUMPAIR (sums over pairs coded by        *)
(*    NUMPAIR).                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_schanuel_thermal_price_score_system = new_definition
 `tr_schanuel_thermal_price_score_system (add:A->A->A) (xs:X->bool)
                                         (shift:A->X->X)
                                         (score:(X->real)->bool) <=>
        monoidal add /\
        (!a x. x IN xs ==> shift a x IN xs) /\
        (!x. x IN xs ==> shift (neutral add) x = x) /\
        (!a b x. x IN xs ==> shift (add a b) x = shift a (shift b x)) /\
        (\x. &0) IN score /\
        (!f g. f IN score /\ g IN score ==> (\x. f x + g x) IN score) /\
        (!f a. f IN score ==> (\x. f (shift a x)) IN score) /\
        (!f. f IN score ==> ?x. x IN xs /\ &0 <= f x)`;;

(* ------------------------------------------------------------------------- *)
(* Spendable functions.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_thermal_price_score_system_score_approx = new_definition
 `tr_schanuel_thermal_price_score_system_score_approx
        (add:A->A->A) (xs:X->bool) (shift:A->X->X) (score:(X->real)->bool)
        (f:X->real) <=>
        !e. &0 < e
            ==> ?s (a:num->A) g.
                  FINITE s /\ ~(s = {}) /\ g IN score /\
                  !x. x IN xs ==> g x <= sum s (\i. f (shift (a i) x) + e)`;;

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SCORE_APPROX = prove
 (`!(add:A->A->A) (xs:X->bool) shift score f.
        tr_schanuel_thermal_price_score_system add xs shift score /\
        f IN score
        ==> tr_schanuel_thermal_price_score_system_score_approx
              add xs shift score f`,
  REWRITE_TAC[tr_schanuel_thermal_price_score_system;
              tr_schanuel_thermal_price_score_system_score_approx] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`{0}`; `\i:num. neutral(add:A->A->A)`; `f:X->real`] THEN
  ASM_SIMP_TAC[FINITE_SING; NOT_INSERT_EMPTY; SUM_SING] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SUM_IN = prove
 (`!(add:A->A->A) (xs:X->bool) shift score (s:num->bool) (a:num->A) g.
        tr_schanuel_thermal_price_score_system add xs shift score /\
        FINITE s /\ g IN score
        ==> (\x. sum s (\i. g (shift (a i) x))) IN score`,
  REWRITE_TAC[tr_schanuel_thermal_price_score_system] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE(s:num->bool)` THEN SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SUM_CLAUSES]);;

let TR_SCHANUEL_THERMAL_PRICE_SUM_NUMPAIR = prove
 (`!(s1:num->bool) s2 (h:num->real).
        FINITE s1 /\ FINITE s2
        ==> sum (IMAGE (\(i,j). NUMPAIR i j) (s1 CROSS s2)) h =
            sum s1 (\i. sum s2 (\j. h (NUMPAIR i j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_IMAGE; FORALL_PAIR_THM; NUMPAIR_INJ; SUM_SUM_PRODUCT;
    CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_ADD = prove
 (`!(add:A->A->A) (xs:X->bool) shift score f g.
        tr_schanuel_thermal_price_score_system add xs shift score /\
        tr_schanuel_thermal_price_score_system_score_approx
          add xs shift score f /\
        tr_schanuel_thermal_price_score_system_score_approx
          add xs shift score g
        ==> tr_schanuel_thermal_price_score_system_score_approx
              add xs shift score (\x. f x + g x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_thermal_price_score_system_score_approx] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num->bool` (X_CHOOSE_THEN `a1:num->A`
    (X_CHOOSE_THEN `g1:X->real` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:num->bool` (X_CHOOSE_THEN `a2:num->A`
    (X_CHOOSE_THEN `g2:X->real` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_schanuel_thermal_price_score_system]) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\(i,j). NUMPAIR i j) ((s1:num->bool) CROSS (s2:num->bool))`;
    `\n. (add:A->A->A) ((a1:num->A) (NUMFST n)) ((a2:num->A) (NUMSND n))`;
    `\x:X. sum (s2:num->bool) (\j. (g1:X->real) (shift ((a2:num->A) j) x)) +
         sum (s1:num->bool) (\i. (g2:X->real) (shift ((a1:num->A) i) x))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS];
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; CROSS_EQ_EMPTY];
    ASM_SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SUM_IN];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SIMP_TAC[TR_SCHANUEL_THERMAL_PRICE_SUM_NUMPAIR; ASSUME `FINITE(s1:num->bool)`;
    ASSUME `FINITE(s2:num->bool)`; NUMPAIR_DEST] THEN
  TRANS_TAC REAL_LE_TRANS `sum (s1:num->bool) (\i. sum (s2:num->bool) (\j.
    (f:X->real) (shift ((a1:num->A) i) (shift ((a2:num->A) j) (x:X))) + e / &2)) +
    sum s1 (\i. sum s2 (\j. (g:X->real) (shift (a2 j) (shift (a1 i) (x:X))) + e /
    &2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`\i j. (f:X->real) (shift ((a1:num->A) i)
                                  (shift ((a2:num->A) j) (x:X))) + e / &2`;
        `s1:num->bool`; `s2:num->bool`] SUM_SWAP)) THEN
      ASM_SIMP_TAC[SUM_LE];
      MATCH_MP_TAC SUM_LE THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SIMP_TAC[GSYM SUM_ADD; ASSUME `FINITE(s1:num->bool)`;
             ASSUME `FINITE(s2:num->bool)`] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[monoidal]]);;

(* ------------------------------------------------------------------------- *)
(* Compactness: a point with nonnegative score, and saturation.              *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PICK = prove
 (`!(add:A->A->A) (top:X topology) shift score f.
        tr_schanuel_thermal_price_score_system add (topspace top) shift score /\
        compact_space top /\ continuous_map (top,euclideanreal) f /\
        tr_schanuel_thermal_price_score_system_score_approx
          add (topspace top) shift score f
        ==> ?x. x IN topspace top /\ &0 <= f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`; REAL_NOT_LE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_schanuel_thermal_price_score_system]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_schanuel_thermal_price_score_system_score_approx]) THEN
  SUBGOAL_THEN `~(topspace top:X->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:X topology`; `f:X->real`; `topspace top:X->bool`]
    CONTINUOUS_MAP_ATTAINS_SUP) THEN
  ASM_REWRITE_TAC[GSYM compact_space; SUBTOPOLOGY_TOPSPACE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(f:X->real) x0 < &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--((f:X->real) x0) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `a:num->A`
    (X_CHOOSE_THEN `g:X->real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:X->real`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:X` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x1:X`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `sum s (\i. (f:X->real) (shift ((a:num->A) i) (x1:X)) + --(f x0) / &2) <=
    sum s (\i:num. f x0 / &2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum s (\i:num. (f:X->real) x0 / &2) < &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUM_CONST; REAL_ARITH `c * m / &2 < &0 <=> &0 < c * --(m / &2)`]
      THEN
    ASM_SMT_TAC[REAL_LT_MUL; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let tr_schanuel_thermal_price_score_system_penalties = new_definition
 `tr_schanuel_thermal_price_score_system_penalties
        (add:A->A->A) (top:X topology) (shift:A->X->X)
        (score:(X->real)->bool) =
        {g | tr_schanuel_thermal_price_score_system_score_approx
               add (topspace top) shift score g /\
             continuous_map (top,euclideanreal) g /\
             !x. x IN topspace top ==> g x <= &0}`;;

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PENALTIES = prove
 (`!(add:A->A->A) (top:X topology) shift score.
        tr_schanuel_thermal_price_score_system add (topspace top) shift score
        ==> (\x. &0) IN tr_schanuel_thermal_price_score_system_penalties
                          add top shift score /\
            (!f g. f IN tr_schanuel_thermal_price_score_system_penalties
                          add top shift score /\
                   g IN tr_schanuel_thermal_price_score_system_penalties
                          add top shift score
                   ==> (\x. f x + g x) IN
                       tr_schanuel_thermal_price_score_system_penalties
                         add top shift score)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_thermal_price_score_system_penalties; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST; REAL_LE_REFL] THEN
    ASM_SMT_TAC[TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SCORE_APPROX;
      tr_schanuel_thermal_price_score_system];
    ASM_SMT_TAC[TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_ADD;
      CONTINUOUS_MAP_REAL_ADD]]);;

let TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_SATURATE = prove
 (`!(add:A->A->A) (top:X topology) shift score f.
        tr_schanuel_thermal_price_score_system add (topspace top) shift score /\
        compact_space top /\ continuous_map (top,euclideanreal) f /\
        tr_schanuel_thermal_price_score_system_score_approx
          add (topspace top) shift score f
        ==> ?x. x IN topspace top /\ &0 <= f x /\
                !g. g IN tr_schanuel_thermal_price_score_system_penalties
                           add top shift score
                    ==> g x = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `pen = tr_schanuel_thermal_price_score_system_penalties
                      (add:A->A->A) (top:X topology) (shift:A->X->X)
                      (score:(X->real)->bool)` THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PENALTIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN pen
        ==> tr_schanuel_thermal_price_score_system_score_approx
              (add:A->A->A) (topspace top) (shift:A->X->X) score g /\
            continuous_map (top,euclideanreal) g /\
            !x:X. x IN topspace top ==> g x <= &0`
  ASSUME_TAC THENL
   [EXPAND_TAC "pen" THEN
    REWRITE_TAC[tr_schanuel_thermal_price_score_system_penalties;
                IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET pen
        ==> (\x:X. sum t (\g:X->real. g x)) IN pen`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[SUM_CLAUSES; INSERT_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPEC `top:X topology` COMPACT_SPACE_FIP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\g. {x:X | x IN topspace top /\ &0 <= f x + g x}) pen`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FORALL_IN_IMAGE; CLOSED_IN_CONTINUOUS_MAP_REAL_LE;
        CONTINUOUS_MAP_REAL_ADD];
      ALL_TAC] THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN X_GEN_TAC `u:(X->bool)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(X->real)->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INTERS_IMAGE; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`add:A->A->A`; `top:X topology`; `shift:A->X->X`;
                   `score:(X->real)->bool`;
                   `\x:X. f x + sum t (\g:X->real. g x)`]
      TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_PICK) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_ADD;
        TR_SCHANUEL_THERMAL_PRICE_SCORE_SYSTEM_ADD];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:X` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    X_GEN_TAC `g:X->real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a b s. &0 <= a + s /\ s <= b ==> &0 <= a + b`) THEN
    EXISTS_TAC `sum t (\g:X->real. g x)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `t = (g:X->real) INSERT (t DELETE g)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    MATCH_MP_TAC(REAL_ARITH `s <= &0 ==> g + s <= g`) THEN
    TRANS_TAC REAL_LE_TRANS `sum (t DELETE (g:X->real)) (\h:X->real. &0)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[SUM_0; REAL_LE_REFL]] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[INTERS_IMAGE; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `x:X`) THEN EXISTS_TAC `x:X` THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(\x:X. &0) IN pen`) o
    SPEC `\x:X. &0`) THEN
  REWRITE_TAC[REAL_ADD_RID] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:X->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. (\y:X. &n * g y) IN pen` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:X->real) x <= &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(g:X->real) x = &0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `--((g:X->real) x)` REAL_ARCH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(f:X->real) x`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  ASM_SMT_TAC[]);;
