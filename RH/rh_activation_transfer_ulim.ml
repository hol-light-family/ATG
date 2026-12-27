(* ========================================================================= *)
(* Ultralimits of sets via ultralimits of witnesses.                         *)
(*                                                                           *)
(* Encoding. Filters are nets, with the conventions of Tensor/lib_nets.ml:   *)
(* p holds eventually along l is eventually p l, l is not trivial is         *)
(* ~trivial_limit l, f tends to the point x of a topological space along l   *)
(* is limit top f x l, f tends to F along l is lib_tendsto f l F, and an     *)
(* ultrafilter is a net u with lib_ultrafilter u. The topological space is   *)
(* a topology top:A topology; its sets are sets of points of type A.         *)
(*                                                                           *)
(* The ultralimit of the sets S i along u is rh_transfer_ulim top u S: the   *)
(* points x of the space such that for every open v containing x, the sets   *)
(* S i do not eventually miss v.                                             *)
(*                                                                           *)
(* The theorems are stated for every net u (it need not be an ultrafilter).  *)
(* In RH_TRANSFER_ULIM_WITNESS the net V of the witnesses is an ultrafilter  *)
(* on the type I#A of index and point pairs; in RH_TRANSFER_ULIM_OF_WITNESS  *)
(* the net V is on an arbitrary type J (a type variable).                    *)
(*                                                                           *)
(* Priority: prioritize_real (no arithmetic is used).                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Tensor/lib_nets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ultralimit of sets.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_ulim = new_definition
 `rh_transfer_ulim (top:A topology) (u:I net) (S:I->A->bool) =
        {x | x IN topspace top /\
             !v. open_in top v /\ x IN v
                 ==> ~eventually (\i. S i INTER v = {}) u}`;;

let RH_TRANSFER_ULIM_IS_CLOSED = prove
 (`!(top:A topology) (u:I net) S. closed_in top (rh_transfer_ulim top u S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closed_in] THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_transfer_ulim] THEN SET_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_DIFF; rh_transfer_ulim; IN_ELIM_THM] THEN
  ASM_SMT_TAC[OPEN_IN_SUBSET]);;

let RH_TRANSFER_ULIM_OF_WITNESS = prove
 (`!(top:A topology) (u:I net) S x (V:J net) i y.
        ~trivial_limit V /\ lib_tendsto i V u /\ limit top y x V /\
        eventually (\j. y j IN S (i j)) V
        ==> x IN rh_transfer_ulim top u S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lib_tendsto; limit; rh_transfer_ulim;
                                  IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
  DISCH_TAC THEN UNDISCH_TAC `~trivial_limit(V:J net)` THEN
  REWRITE_TAC[trivial_limit] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (S:I->A->bool) i INTER v = {}`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually (\j. (S:I->A->bool) ((i:J->I) j) INTER v = {} /\
                    (y:J->A) j IN v /\ y j IN S (i j)) V`
  MP_TAC THENL [ASM_REWRITE_TAC[EVENTUALLY_AND]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN SET_TAC[]);;

let RH_TRANSFER_ULIM_WITNESS = prove
 (`!(top:A topology) (u:I net) S x.
        x IN rh_transfer_ulim top u S
        ==> ?(V:(I#A)net) i y.
                lib_ultrafilter V /\ lib_tendsto i V u /\
                limit top y x V /\ eventually (\j. y j IN S (i j)) V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_ulim; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")) THEN
  SUBGOAL_THEN `~(netfilter(u:I net) = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_TOPSPACE; eventually];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {{z:I#A | FST z IN d DIFF netlimits u /\ SND z IN w /\
                  SND z IN S(FST z)} | d,w |
         d IN netfilter u /\ open_in top w /\ x IN w}` THEN
  SUBGOAL_THEN `!s t:I#A->bool. s IN B /\ t IN B ==> s INTER t IN B`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d1:I->bool` (X_CHOOSE_THEN `w1:A->bool` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `d2:I->bool` (X_CHOOSE_THEN `w2:A->bool` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`d1 INTER d2:I->bool`; `w1 INTER w2:A->bool`] THEN
    ASM_SIMP_TAC[NET; OPEN_IN_INTER; IN_INTER] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d:I->bool. d IN netfilter u` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~trivial_limit(lib_net_of B) /\
    (!p. eventually p u ==> eventually (\z:I#A. p (FST z)) (lib_net_of B)) /\
    (!w. open_in top w /\ x IN w
         ==> eventually (\z:I#A. SND z IN w) (lib_net_of B)) /\
    eventually (\z:I#A. SND z IN S(FST z)) (lib_net_of B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF] THEN
    SUBGOAL_THEN `~(B:(I#A->bool)->bool = {})` (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "B" THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[OPEN_IN_TOPSPACE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `s:I#A->bool` THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `d':I->bool` (X_CHOOSE_THEN `w:A->bool`
           STRIP_ASSUME_TAC)) MP_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REMOVE_THEN "U" (MP_TAC o SPEC `w:A->bool`) THEN
      ASM_REWRITE_TAC[eventually; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `d':I->bool`) THEN
      ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~((S:I->A->bool) i INTER w = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
      DISCH_THEN(X_CHOOSE_TAC `a:A`) THEN
      EXISTS_TAC `(i:I,a:A)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:I->bool` THEN ASM_REWRITE_TAC[eventually] THEN
      DISCH_THEN(X_CHOOSE_THEN `d':I->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `{z:I#A | FST z IN d' DIFF netlimits u /\
                           SND z IN topspace top /\ SND z IN S(FST z)}` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "B" THEN ASM_SMT_TAC[OPEN_IN_TOPSPACE];
        ASM_SMT_TAC[]];
      X_GEN_TAC `w:A->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `{z:I#A | FST z IN d DIFF netlimits u /\
                           SND z IN w /\ SND z IN S(FST z)}` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "B" THEN ASM_SMT_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
      EXISTS_TAC `{z:I#A | FST z IN d DIFF netlimits u /\
                           SND z IN topspace top /\ SND z IN S(FST z)}` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "B" THEN ASM_SMT_TAC[OPEN_IN_TOPSPACE];
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[LIB_ULTRAFILTER_EXISTS; lib_tendsto; limit]);;

let RH_TRANSFER_ULIM_MONO = prove
 (`!(top:A topology) (u:I net) S S'.
        eventually (\i. S i SUBSET S' i) u
        ==> rh_transfer_ulim top u S SUBSET rh_transfer_ulim top u S'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; rh_transfer_ulim; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `eventually (\i. (S':I->A->bool) i INTER v = {}) u` THEN
  UNDISCH_TAC `eventually (\i. (S:I->A->bool) i SUBSET S' i) u` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN SET_TAC[]);;

let RH_TRANSFER_ULIM_UNION = prove
 (`!(top:A topology) (u:I net) S S'.
        rh_transfer_ulim top u (\i. S i UNION S' i) =
        rh_transfer_ulim top u S UNION rh_transfer_ulim top u S'`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_UNION; rh_transfer_ulim; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [REWRITE_TAC[TAUT `p ==> q \/ r <=> p /\ ~q ==> r`; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v1:A->bool` STRIP_ASSUME_TAC)) THEN
    X_GEN_TAC `v2:A->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v1 INTER v2:A->bool`) THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
    UNDISCH_TAC `eventually (\i. (S:I->A->bool) i INTER v1 = {}) u` THEN
    UNDISCH_TAC `eventually (\i. (S':I->A->bool) i INTER v2 = {}) u` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN SET_TAC[];
    STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`) THEN ASM_SMT_TAC[EVENTUALLY_MONO]]);;

let RH_TRANSFER_ULIM_SUBSET_CLOSED = prove
 (`!(top:A topology) (u:I net) S C.
        closed_in top C /\ eventually (\i. S i SUBSET C) u
        ==> rh_transfer_ulim top u S SUBSET C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closed_in] THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; rh_transfer_ulim; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN C` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `topspace top DIFF C:A->bool`) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO]);;

let RH_TRANSFER_ULIM_EMPTY = prove
 (`!(top:A topology) (u:I net) S.
        eventually (\i. S i = {}) u ==> rh_transfer_ulim top u S = {}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[NOT_IN_EMPTY; rh_transfer_ulim; IN_ELIM_THM] THEN
  ASM_SMT_TAC[OPEN_IN_TOPSPACE; EVENTUALLY_MONO]);;
