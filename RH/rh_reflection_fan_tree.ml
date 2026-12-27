(* ========================================================================= *)
(* Half-space decision trees for a fan. The sectors of a fan are cut out by  *)
(* their sides (inner normals); a binary search certificate of logarithmic   *)
(* depth sorts points into bins (branches may be taken arbitrarily on the    *)
(* boundaries; RH_FAN_SEARCH); an open bin meets only its own closed bin     *)
(* (RH_FAN_UNIQUE).                                                          *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_fan_basic.ml).                                 *)
(*  - A fan is the data n x y cut with rh_fan n x y cut; its bins are the    *)
(*    set rh_fan_bins n of the type rh_fan_bin. The normal of index j is     *)
(*    rh_fan_normal x y cut j (a number j; meaningful for j <= n), the       *)
(*    sides of the bin i are the set rh_fan_sides n x y cut i (finite,       *)
(*    RH_FAN_CARD_SIDES). Inner products are dot.                            *)
(*  - A search certificate is the inductive predicate                        *)
(*    rh_fan_search n x y cut path d (path a set of normals); leaves are     *)
(*    bins in rh_fan_bins n, and their paths are finite.                     *)
(*  - The lemmas on sides, inside and cover hold for every bin (the formulas *)
(*    do not depend on the bin being one of the n + 3 bins of the fan);      *)
(*    RH_FAN_UNIQUE ranges over rh_fan_bins n.                               *)
(*  - The lemmas RH_FAN_FRONT_LEAF and RH_FAN_FRONT_SEARCH are internal.     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Normals and sides.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_BINS_MEMBER = prove
 (`!n. rh_fan_bin_back IN rh_fan_bins n /\
       rh_fan_bin_low IN rh_fan_bins n /\
       rh_fan_bin_high IN rh_fan_bins n /\
       (!i. rh_fan_bin_mid i IN rh_fan_bins n <=> i < n)`,
  REWRITE_TAC[rh_fan_bins; IN_UNION; IN_INSERT; IN_IMAGE; NOT_IN_EMPTY;
              IN_ELIM_THM; GSYM(distinctness "rh_fan_bin");
                injectivity "rh_fan_bin"] THEN
  MESON_TAC[]);;

let rh_fan_normal = new_definition
 `rh_fan_normal (x:real^2) (y:real^2) (cut:num->real) (j:num) =
    y - cut j % x`;;

let RH_FAN_NORMAL_NE_ZERO = prove
 (`!n x y cut j.
        rh_fan n x y cut ==> ~(rh_fan_normal x y cut j = vec 0)`,
  SIMP_TAC[rh_fan; rh_fan_normal]);;

let rh_fan_sides = define
 `(rh_fan_sides (n:num) (x:real^2) (y:real^2) (cut:num->real)
                rh_fan_bin_back = {--x}) /\
  (rh_fan_sides n x y cut rh_fan_bin_low =
     {x, --(rh_fan_normal x y cut 0)}) /\
  (rh_fan_sides n x y cut (rh_fan_bin_mid i) =
     {x, rh_fan_normal x y cut i, --(rh_fan_normal x y cut (i + 1))}) /\
  (rh_fan_sides n x y cut rh_fan_bin_high = {x, rh_fan_normal x y cut n})`;;

let RH_FAN_SIDE_NE_ZERO = prove
 (`!n x y cut i v.
        rh_fan n x y cut /\ v IN rh_fan_sides n x y cut i ==> ~(v = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:real^2 = vec 0) /\ !j. ~(rh_fan_normal x y cut j = vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_fan; RH_FAN_NORMAL_NE_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN STRIP_TAC THEN
  UNDISCH_TAC `(v:real^2) IN rh_fan_sides n x y cut i` THEN
  ASM_REWRITE_TAC[rh_fan_sides; IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_NEG_EQ_0]);;

let RH_FAN_CARD_SIDES = prove
 (`!n x y cut i.
        FINITE (rh_fan_sides n x y cut i) /\
        CARD (rh_fan_sides n x y cut i) <= 3`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_fan_sides; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES] THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let RH_FAN_MEM_INSIDE_IFF = prove
 (`!n x y cut i P.
        P IN rh_fan_inside n x y cut i <=>
        !v. v IN rh_fan_sides n x y cut i ==> &0 < v dot P`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_fan_inside; rh_fan_sides; rh_fan_normal; FORALL_IN_INSERT;
    NOT_IN_EMPTY; IN_ELIM_THM; DOT_LNEG; DOT_LSUB; DOT_LMUL] THEN REAL_ARITH_TAC);;

let RH_FAN_MEM_COVER_IFF = prove
 (`!n x y cut i P.
        P IN rh_fan_cover n x y cut i <=>
        !v. v IN rh_fan_sides n x y cut i ==> &0 <= v dot P`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_fan_cover; rh_fan_sides; rh_fan_normal; FORALL_IN_INSERT;
    NOT_IN_EMPTY; IN_ELIM_THM; DOT_LNEG; DOT_LSUB; DOT_LMUL] THEN REAL_ARITH_TAC);;

let RH_FAN_INSIDE_SUBSET_COVER = prove
 (`!n x y cut i.
        rh_fan_inside n x y cut i SUBSET rh_fan_cover n x y cut i`,
  ASM_SIMP_TAC[SUBSET; RH_FAN_MEM_INSIDE_IFF; RH_FAN_MEM_COVER_IFF; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Binary search certificates.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_FAN_SEARCH_RULES,RH_FAN_SEARCH_INDUCT,RH_FAN_SEARCH_CASES =
  new_inductive_definition
 `(!n x y cut (path:real^2->bool) (d:num) i.
      FINITE path /\ i IN rh_fan_bins n /\
      rh_fan_sides n x y cut i SUBSET path
      ==> rh_fan_search n x y cut path d) /\
  (!n x y cut (path:real^2->bool) (d:num) v.
      ~(v = vec 0) /\
      rh_fan_search n x y cut (v INSERT path) d /\
      rh_fan_search n x y cut ((--v) INSERT path) d
      ==> rh_fan_search n x y cut path (d + 1))`;;

let RH_FAN_FRONT_LEAF = prove
 (`!n x y cut (pth:real^2->bool) (d:num) (a:num).
        a <= n + 1 /\ FINITE pth /\ x IN pth /\
        (!j. j <= n /\ a = j + 1 ==> rh_fan_normal x y cut j IN pth) /\
        (!j. j <= n /\ a = j ==> --(rh_fan_normal x y cut j) IN pth)
        ==> rh_fan_search n x y cut pth d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 RH_FAN_SEARCH_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `a = 0 \/ (?k. k < n /\ a = k + 1) \/ a = n + 1`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a = n + 1` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a - 1` THEN ASM_ARITH_TAC;
    EXISTS_TAC `rh_fan_bin_low`;
    EXISTS_TAC `rh_fan_bin_mid k`;
    EXISTS_TAC `rh_fan_bin_high`] THEN
  ASM_REWRITE_TAC[RH_FAN_BINS_MEMBER; rh_fan_sides; INSERT_SUBSET;
                  EMPTY_SUBSET] THEN
  ASM_SMT_TAC[]);;

let RH_FAN_FRONT_SEARCH = prove
 (`!n x y cut d a b (pth:real^2->bool).
        rh_fan n x y cut /\
        a <= b /\ b <= n + 1 /\ b < a + 2 EXP d /\ FINITE pth /\ x IN pth /\
        (!j. j <= n /\ a = j + 1 ==> rh_fan_normal x y cut j IN pth) /\
        (!j. j <= n /\ b = j ==> --(rh_fan_normal x y cut j) IN pth)
        ==> rh_fan_search n x y cut pth d`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[RH_FAN_FRONT_LEAF];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:num = b` THENL
   [ASM_SMT_TAC[RH_FAN_FRONT_LEAF];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. 2 * j <= a + b /\ a + b < 2 * j + 2` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(a + b) DIV 2` THEN
    MP_TAC(SPECL [`a + b:num`; `2`] DIVISION) THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP]) THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC(CONJUNCT2 RH_FAN_SEARCH_RULES) THEN
  EXISTS_TAC `rh_fan_normal x y cut j` THEN
  ASM_SIMP_TAC[RH_FAN_NORMAL_NE_ZERO] THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`j + 1`; `b:num`];
    MAP_EVERY EXISTS_TAC [`a:num`; `j:num`]] THEN
  ASM_SMT_TAC[FINITE_INSERT]);;

let RH_FAN_SEARCH = prove
 (`!n x y cut d.
        rh_fan n x y cut /\ n + 2 <= 2 EXP d
        ==> rh_fan_search n x y cut {} (d + 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT2 RH_FAN_SEARCH_RULES) THEN
  EXISTS_TAC `x:real^2` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[rh_fan];
    MATCH_MP_TAC RH_FAN_FRONT_SEARCH THEN
    MAP_EVERY EXISTS_TAC [`0`; `n + 1`] THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC(CONJUNCT1 RH_FAN_SEARCH_RULES) THEN
    EXISTS_TAC `rh_fan_bin_back` THEN
    REWRITE_TAC[RH_FAN_BINS_MEMBER; rh_fan_sides; FINITE_INSERT;
                FINITE_EMPTY; SUBSET_REFL]]);;

let RH_FAN_CUT_MUL_MONO = prove
 (`!n x y cut a b (P:real^2).
        rh_fan n x y cut /\ &0 < x dot P /\ a <= b /\ b <= n
        ==> cut a * (x dot P) <= cut b * (x dot P)`,
  ASM_SIMP_TAC[rh_fan; REAL_LE_RMUL; REAL_LT_IMP_LE]);;

let RH_FAN_UNIQUE = prove
 (`!n x y cut (P:real^2) i j.
        rh_fan n x y cut /\ i IN rh_fan_bins n /\ j IN rh_fan_bins n /\
        P IN rh_fan_inside n x y cut i /\ P IN rh_fan_cover n x y cut j
        ==> i = j`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `j:rh_fan_bin` (cases "rh_fan_bin")) THEN
  MP_TAC(ISPEC `i:rh_fan_bin` (cases "rh_fan_bin")) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_fan_inside; rh_fan_cover; IN_ELIM_THM;
                              RH_FAN_BINS_MEMBER]) THEN
  REWRITE_TAC[GSYM(distinctness "rh_fan_bin");
              injectivity "rh_fan_bin"] THEN
  TRY ASM_REAL_ARITH_TAC THENL
   [MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `0`; `a:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
    MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `0`; `n:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
    MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `0`; `a:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
     (ARITH_RULE `a:num = a' \/ a < a' \/ a' < a`) THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                    `a + 1`; `a':num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
      MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                    `a' + 1`; `a:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO)];
    MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `a + 1`; `n:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
    MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `0`; `n:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO);
    MP_TAC(SPECL [`n:num`; `x:real^2`; `y:real^2`; `cut:num->real`;
                  `a + 1`; `n:num`; `P:real^2`] RH_FAN_CUT_MUL_MONO)] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]));;
