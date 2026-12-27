(* ========================================================================= *)
(* Maps with equal-sized fibers: utilities for repeating finite lists and    *)
(* changing their indexing. Two maps from one finite set to another, both    *)
(* with equal-sized fibers, agree after a permutation of the domain          *)
(* (ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PERM).                                  *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_core.ml).                                 *)
(* - abc_transport_even_fibers t s f: f maps t into s with fibers of equal   *)
(*   CARD over the points of s.                                              *)
(* - Bijections onto a product are BIJ e t (s CROSS u); the numbers below n  *)
(*   are the set of k with k < n; a permutation of t is e permutes t.        *)
(* - ABC_TRANSPORT_EVEN_FIBERS_OF_PROD, _FST and _SND assume the relevant    *)
(*   sets finite, since CARD of an infinite set is unspecified in HOL. The   *)
(*   statements quantify over the index sets.                                *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_core.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Constructions.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_EVEN_FIBERS_CARD_BIJ = prove
 (`!(e:J->P) (t:J->bool) (w:P->bool) (Q:P->bool).
        FINITE t /\ BIJ e t w
        ==> CARD {j | j IN t /\ Q(e j)} = CARD {p | p IN w /\ Q p}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p | p IN w /\ Q p} = IMAGE (e:J->P) {j | j IN t /\ Q(e j)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BIJ; SURJ; IN_IMAGE];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BIJ; INJ];
      ASM_SMT_TAC[FINITE_SUBSET]]]);;

let ABC_TRANSPORT_EVEN_FIBERS_CARD_SLICE = prove
 (`!(s:I->bool) (u:K->bool) a.
        FINITE u /\ a IN s
        ==> CARD {p | p IN s CROSS u /\ FST p = a} = CARD u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p | p IN (s:I->bool) CROSS (u:K->bool) /\ FST p = a} =
                IMAGE (\b. (a,b)) u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM;
                PAIR_EQ] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[CARD_IMAGE_INJ]]);;

let ABC_TRANSPORT_EVEN_FIBERS_OF_PROD = prove
 (`!(t:J->bool) (s:I->bool) (u:K->bool) (f:J->I) (e:J->I#K).
        FINITE t /\ BIJ e t (s CROSS u) /\ (!j. j IN t ==> FST(e j) = f j)
        ==> abc_transport_even_fibers t s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_even_fibers] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; IN_CROSS_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. CARD {j | j IN t /\ (f:J->I) j = a} =
        CARD {p | p IN (s:I->bool) CROSS (u:K->bool) /\ FST p = a}`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `a:I` THEN
    ASM_SIMP_TAC[GSYM ABC_TRANSPORT_EVEN_FIBERS_CARD_BIJ] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE((s:I->bool) CROSS (u:K->bool))` MP_TAC THENL
   [SUBGOAL_THEN `(s:I->bool) CROSS (u:K->bool) = IMAGE (e:J->I#K) t`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BIJ; SURJ; IN_IMAGE];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_CROSS_EQ; ABC_TRANSPORT_EVEN_FIBERS_CARD_SLICE;
    FINITE_EMPTY]);;

let ABC_TRANSPORT_EVEN_FIBERS_EQUIV = prove
 (`!(t:J->bool) (s:I->bool) (e:J->I).
        BIJ e t s ==> abc_transport_even_fibers t s e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abc_transport_even_fibers] THEN
  SUBGOAL_THEN `!a. a IN s ==> CARD {j | j IN t /\ (e:J->I) j = a} = 1`
    (fun th -> SIMP_TAC[th]) THEN
  X_GEN_TAC `a:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:I`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:J` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{j | j IN t /\ (e:J->I) j = a} = {j0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
    REWRITE_TAC[CARD_SING]]);;

let ABC_TRANSPORT_EVEN_FIBERS_ID = prove
 (`!s:I->bool. abc_transport_even_fibers s s (\x. x)`,
  ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_EQUIV; BIJ; INJ; SURJ]);;

let ABC_TRANSPORT_EVEN_FIBERS_FST = prove
 (`!(s:I->bool) (u:K->bool).
        FINITE u ==> abc_transport_even_fibers (s CROSS u) s FST`,
  ASM_SMT_TAC[abc_transport_even_fibers; IN_CROSS_FST_SND;
    ABC_TRANSPORT_EVEN_FIBERS_CARD_SLICE]);;

let ABC_TRANSPORT_EVEN_FIBERS_CARD_SLICE_SND = prove
 (`!(s:I->bool) (u:K->bool) b.
        FINITE s /\ b IN u
        ==> CARD {p | p IN s CROSS u /\ SND p = b} = CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p | p IN (s:I->bool) CROSS (u:K->bool) /\ SND p = b} =
                IMAGE (\a. (a,b)) s` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_CROSS; FORALL_PAIR_THM;
                PAIR_EQ] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[CARD_IMAGE_INJ]]);;

let ABC_TRANSPORT_EVEN_FIBERS_SND = prove
 (`!(s:I->bool) (u:K->bool).
        FINITE s ==> abc_transport_even_fibers (s CROSS u) u SND`,
  ASM_SMT_TAC[abc_transport_even_fibers; IN_CROSS_FST_SND;
    ABC_TRANSPORT_EVEN_FIBERS_CARD_SLICE_SND]);;

(* ------------------------------------------------------------------------- *)
(* Counting.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_EVEN_FIBERS_CARD_MUL = prove
 (`!(t:J->bool) (s:I->bool) f i.
        FINITE t /\ FINITE s /\ abc_transport_even_fibers t s f /\ i IN s
        ==> CARD s * CARD {j | j IN t /\ f j = i} = CARD t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_even_fibers] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(t:J->bool) = nsum (s:I->bool) (\a. CARD {j | j IN t /\ (f:J->I) j = a})`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:J->I`; `\x:J. 1`; `t:J->bool`] NSUM_IMAGE_GEN) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NSUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      X_GEN_TAC `a:I` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
      SUBGOAL_THEN `{j | j IN t /\ (f:J->I) j = a} = {}`
        (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_CONST; NSUM_EQ]);;

let ABC_TRANSPORT_EVEN_FIBERS_CARD_FIBER = prove
 (`!(t:J->bool) (s:I->bool) f i.
        FINITE t /\ FINITE s /\ abc_transport_even_fibers t s f /\ i IN s
        ==> CARD {j | j IN t /\ f j = i} = CARD t DIV CARD s`,
  ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_CARD_MUL; DIV_MULT; CARD_EQ_0]);;

(* Assign coordinates in each fiber. *)

let ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD = prove
 (`!(t:J->bool) (s:I->bool) f.
        FINITE t /\ FINITE s /\ abc_transport_even_fibers t s f
        ==> ?e:J->I#num.
              BIJ e t (s CROSS {k | k < CARD t DIV CARD s}) /\
              !j. j IN t ==> FST(e j) = f j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN s
        ==> ?g:J->num.
              (!x. x IN {j | j IN t /\ (f:J->I) j = a}
                   ==> g x IN {k | k < CARD(t:J->bool) DIV CARD(s:I->bool)}) /\
              (!y. y IN {k | k < CARD t DIV CARD s}
                   ==> ?x. x IN {j | j IN t /\ f j = a} /\ g x = y) /\
              (!x y. x IN {j | j IN t /\ f j = a} /\
                     y IN {j | j IN t /\ f j = a} /\ g x = g y
                     ==> x = y)`
  MP_TAC THENL
   [X_GEN_TAC `a:I` THEN DISCH_TAC THEN MATCH_MP_TAC CARD_EQ_BIJECTION THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC ABC_TRANSPORT_EVEN_FIBERS_CARD_FIBER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:I->J->num`) THEN
  EXISTS_TAC `\j:J. ((f:J->I) j,(g:I->J->num) (f j) j)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_even_fibers]) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS; IN_ELIM_THM; PAIR_EQ;
              FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_EVEN_FIBERS_DVD = prove
 (`!(t:J->bool) (s:I->bool) f.
        FINITE t /\ FINITE s /\ abc_transport_even_fibers t s f
        ==> CARD s divides CARD t`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:I->bool = {}` THENL
   [SUBGOAL_THEN `t:J->bool = {}` (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_even_fibers]) THEN
      ASM SET_TAC[];
      REWRITE_TAC[DIVIDES_0]];
    ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_CARD_MUL; divides]]);;

let ABC_TRANSPORT_EVEN_FIBERS_EXISTS_OF_DVD = prove
 (`!(t:J->bool) (s:I->bool).
        FINITE t /\ FINITE s /\ CARD s divides CARD t
        ==> ?f. abc_transport_even_fibers t s f`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d:num` o REWRITE_RULE[divides]) THEN
  MP_TAC(ISPECL [`t:J->bool`; `(s:I->bool) CROSS {k:num | k < d}`]
         CARD_EQ_BIJECTION) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:J->I#num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j:J. FST((e:J->I#num) j)` THEN
  ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_OF_PROD; BIJ; INJ; SURJ]);;

let ABC_TRANSPORT_EVEN_FIBERS_COMP = prove
 (`!(u:K->bool) (t:J->bool) (s:I->bool) f g.
        FINITE u /\ FINITE t /\ FINITE s /\
        abc_transport_even_fibers t s f /\ abc_transport_even_fibers u t g
        ==> abc_transport_even_fibers u s (f o g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  MP_TAC(ISPECL [`u:K->bool`; `t:J->bool`; `g:K->J`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`CARD(t:J->bool) DIV CARD(s:I->bool)`,`c1:num`) THEN
  SPEC_TAC(`CARD(u:K->bool) DIV CARD(t:J->bool)`,`c2:num`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS_FST_SND; IN_ELIM_THM;
              FORALL_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:K->J#num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:J->I#num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:K`,`:J`; `:num#num`,`:K`]
                 ABC_TRANSPORT_EVEN_FIBERS_OF_PROD) THEN
  EXISTS_TAC `{k:num | k < c1} CROSS {k:num | k < c2}` THEN
  EXISTS_TAC `\j:K. (FST((e1:J->I#num)(FST((e2:K->J#num) j))),
                     (SND(e1(FST(e2 j))),SND(e2 j)))` THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS_FST_SND; FORALL_PAIR_THM;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* Align two maps by permuting the domain. *)

let ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PERM = prove
 (`!(t:J->bool) (s:I->bool) f g.
        FINITE t /\ FINITE s /\
        abc_transport_even_fibers t s f /\ abc_transport_even_fibers t s g
        ==> ?e. e permutes t /\ !j. j IN t ==> f j = g (e j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:J->bool`; `s:I->bool`; `g:J->I`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`CARD(t:J->bool) DIV CARD(s:I->bool)`,`c:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:J->I#num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:J->I#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`e2:J->I#num`; `t:J->bool`;
                 `(s:I->bool) CROSS {k:num | k < c}`]
         BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:I#num->J` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j:J. if j IN t then (h:I#num->J)((e1:J->I#num) j) else j` THEN
  ASM_SMT_TAC[PERMUTES_FINITE_INJECTIVE]);;
