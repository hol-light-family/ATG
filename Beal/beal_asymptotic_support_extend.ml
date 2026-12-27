(* ========================================================================= *)
(* Library support of Beal/beal_asymptotic.ml: the algebraic extension of    *)
(* linear functionals on spaces of real functions.                           *)
(*                                                                           *)
(*   BEAL_ASYM_SUPPORT_LINEAR_EXTENSION                                      *)
(*     a linear functional f on a linear subspace W of the real functions on *)
(*     a type extends to a linear functional on ALL functions.               *)
(*                                                                           *)
(* A real vector space is here a set of functions A->real closed under sums  *)
(* and scalar multiples at the points (as in Tensor/lib_riesz_extension.ml). *)
(* No hypothesis that W is nonempty is needed. LIB_RIESZ_HAHN_BANACH of that *)
(* file cannot give the statement (it needs a dominating sublinear           *)
(* functional). Proof: Zorn (ZL_SUBSETS_UNIONS_NONEMPTY, Library/wo.ml) on   *)
(* the graphs of linear functionals that contain the graph of f; a graph     *)
(* whose domain misses z extends to the span by z |-> &0, so a maximal graph *)
(* is total.                                                                 *)
(*                                                                           *)
(* Used in Beal/beal_asymptotic.ml (BEAL_ASYM_ST_EXISTS: the standard part,  *)
(* W the convergent families, f the limit) and in Beal/beal_mean_solve.ml.   *)
(* Inputs: Library/wo.ml, through Beal/pbeal_prelude.ml.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_ASYM_SUPPORT_LINEAR_EXTENSION = prove
 (`!(W:(A->real)->bool) f.
        (!x y. x IN W /\ y IN W ==> (\a. x a + y a) IN W) /\
        (!c x. x IN W ==> (\a. c * x a) IN W) /\
        (!x y. x IN W /\ y IN W ==> f (\a. x a + y a) = f x + f y) /\
        (!c x. x IN W ==> f (\a. c * x a) = c * f x)
        ==> ?L. (!x y. L (\a. x a + y a) = L x + L y) /\
                (!c x. L (\a. c * x a) = c * L x) /\
                (!x. x IN W ==> L x = f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wadd")
   (CONJUNCTS_THEN2 (LABEL_TAC "wmul")
     (CONJUNCTS_THEN2 (LABEL_TAC "fadd") (LABEL_TAC "fmul")))) THEN
  ASM_CASES_TAC `W:(A->real)->bool = {}` THENL
   [EXISTS_TAC `\x:A->real. &0` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_ADD_LID; REAL_MUL_RZERO];
    ALL_TAC] THEN
  (* the zero function is in W and f vanishes there *)
  SUBGOAL_THEN `(\a:A. &0) IN W /\ (f:(A->real)->real) (\a. &0) = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `w:A->real` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    USE_THEN "wmul" (MP_TAC o SPECL [`&0`; `w:A->real`]) THEN
    USE_THEN "fmul" (MP_TAC o SPECL [`&0`; `w:A->real`]) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* a maximal graph of a linear functional that contains the graph of f *)
  MP_TAC(ISPEC
   `\G:((A->real)#real)->bool.
        (!x r y s. (x,r) IN G /\ (y,s) IN G
                   ==> ((\a. x a + y a),r + s) IN G) /\
        (!c x r. (x,r) IN G ==> ((\a. c * x a),c * r) IN G) /\
        (!x r s. (x,r) IN G /\ (x,s) IN G ==> r = s) /\
        (!x. x IN W ==> (x,(f:(A->real)->real) x) IN G)`
   ZL_SUBSETS_UNIONS_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `{(x,(f:(A->real)->real) x) | x IN W}` THEN
      SUBGOAL_THEN `!x r. (x,r) IN {(x,(f:(A->real)->real) x) | x IN W} <=>
                          x IN W /\ r = f x`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THENL
       [USE_THEN "wadd" (fun th -> ASM_SIMP_TAC[]) THEN
        USE_THEN "fadd" (fun th -> ASM_SIMP_TAC[th]);
        USE_THEN "wmul" (fun th -> ASM_SIMP_TAC[]) THEN
        USE_THEN "fmul" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    X_GEN_TAC `cc:(((A->real)#real)->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `g0:((A->real)#real)->bool`)
      (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "chain"))) THEN
    REWRITE_TAC[IN_UNIONS] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `t1:((A->real)#real)->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t2:((A->real)#real)->bool` STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "chain" (MP_TAC o SPECL [`t1:((A->real)#real)->bool`;
                                           `t2:((A->real)#real)->bool`]) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ASM_MESON_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `t1:((A->real)#real)->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t2:((A->real)#real)->bool` STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "chain" (MP_TAC o SPECL [`t1:((A->real)#real)->bool`;
                                           `t2:((A->real)#real)->bool`]) THEN
      ASM_SMT_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:((A->real)#real)->bool`
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2 (LABEL_TAC "g2")
        (CONJUNCTS_THEN2 (LABEL_TAC "g3") (LABEL_TAC "g4"))))
      (LABEL_TAC "max"))) THEN
  SUBGOAL_THEN `((\a:A. &0),&0) IN (G:((A->real)#real)->bool)`
  (LABEL_TAC "g0") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t x r y r'.
        (x,r) IN G /\ (y,r') IN G
        ==> ((\a:A. s * x a + t * y a),s * r + t * r') IN
            (G:((A->real)#real)->bool)`
  (LABEL_TAC "gcomb") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "g1" (MP_TAC o SPECL
     [`\a:A. s * (x:A->real) a`; `s * r:real`;
      `\a:A. t * (y:A->real) a`; `t * r':real`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN USE_THEN "g2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maximal graph is total: otherwise extend it by z |-> &0 *)
  SUBGOAL_THEN `!z:A->real. ?r. (z,r) IN (G:((A->real)#real)->bool)`
  (LABEL_TAC "tot") THENL
   [X_GEN_TAC `z:A->real` THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    ABBREV_TAC
     `G' = {((\a:A. x a + t * z a),r) | x,r,t | (x:A->real,r:real) IN G}` THEN
    SUBGOAL_THEN
     `!y s. (y,s) IN (G':((A->real)#real)->bool) <=>
            ?x t. (x,s) IN G /\ y = (\a:A. x a + t * z a)`
    (LABEL_TAC "gp") THENL
     [EXPAND_TAC "G'" THEN REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
      REPEAT GEN_TAC THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A->real` (X_CHOOSE_THEN `r:real`
          (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC))) THEN
        MAP_EVERY EXISTS_TAC [`x:A->real`; `t:real`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:A->real`
          (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`x:A->real`; `s:real`; `t:real`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "max" (MP_TAC o SPEC `G':((A->real)#real)->bool`) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun eq ->
        UNDISCH_TAC
         `~(?r. ((z:A->real),r) IN (G:((A->real)#real)->bool))` THEN
        REWRITE_TAC[] THEN EXISTS_TAC `&0` THEN
        SUBGOAL_THEN `((z:A->real),&0) IN (G':((A->real)#real)->bool)`
        MP_TAC THENL
         [USE_THEN "gp" (fun th -> REWRITE_TAC[th]) THEN
          MAP_EVERY EXISTS_TAC [`\a:A. &0`; `&1`] THEN
          ASM_SIMP_TAC[REAL_ADD_LID; REAL_MUL_LID; ETA_AX];
          REWRITE_TAC[eq]])] THEN
    USE_THEN "gp" (fun th -> REWRITE_TAC[th; SUBSET; FORALL_PAIR_THM]) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`y1:A->real`; `s1:real`; `y2:A->real`; `s2:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x1:A->real` (X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `x2:A->real`
         (X_CHOOSE_THEN `t2:real` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`\a:A. (x1:A->real) a + x2 a`; `t1 + t2:real`] THEN
      CONJ_TAC THENL
       [USE_THEN "g1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`c:real`; `y1:A->real`; `s1:real`] THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:A->real`
       (X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`\a:A. c * (x1:A->real) a`; `c * t1:real`] THEN
      CONJ_TAC THENL
       [USE_THEN "g2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`y:A->real`; `s1:real`; `s2:real`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x1:A->real` (X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `x2:A->real`
         (X_CHOOSE_THEN `t2:real` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `!a:A. x1 a + t1 * z a = x2 a + t2 * z a`
      (LABEL_TAC "pt") THENL
       [UNDISCH_TAC `(y:A->real) = (\a. x2 a + t2 * z a)` THEN
        ASM_REWRITE_TAC[FUN_EQ_THM];
        ALL_TAC] THEN
      ASM_CASES_TAC `t1:real = t2` THENL
       [SUBGOAL_THEN `(x1:A->real) = x2` SUBST_ALL_TAC THENL
         [ASM_SMT_TAC[FUN_EQ_THM];
          ASM_SMT_TAC[]];
        UNDISCH_TAC
         `~(?r. ((z:A->real),r) IN (G:((A->real)#real)->bool))` THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        EXISTS_TAC `inv(t2 - t1) * s1 + --inv(t2 - t1) * s2` THEN
        SUBGOAL_THEN
         `(z:A->real) = (\a. inv(t2 - t1) * x1 a + --inv(t2 - t1) * x2 a)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
          REMOVE_THEN "pt" (MP_TAC o SPEC `a:A`) THEN
          UNDISCH_TAC `~(t1:real = t2)` THEN CONV_TAC REAL_FIELD;
          USE_THEN "gcomb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `x:A->real` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:A->real`; `&0`] THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A->real`; `r:real`] THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:A->real`; `&0`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; ETA_AX]];
    ALL_TAC] THEN
  (* the functional of the total graph *)
  EXISTS_TAC `\x:A->real. @r. (x,r) IN (G:((A->real)#real)->bool)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:A->real. (x,(@r. (x,r) IN (G:((A->real)#real)->bool))) IN G`
  (LABEL_TAC "sel") THENL
   [GEN_TAC THEN CONV_TAC SELECT_CONV THEN USE_THEN "tot" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [USE_THEN "g3" MATCH_MP_TAC THEN
    EXISTS_TAC `\a:A. (x:A->real) a + y a` THEN CONJ_TAC THENL
     [USE_THEN "sel" MATCH_ACCEPT_TAC;
      USE_THEN "g1" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "sel" MATCH_ACCEPT_TAC];
    USE_THEN "g3" MATCH_MP_TAC THEN
    EXISTS_TAC `\a:A. c * (x:A->real) a` THEN CONJ_TAC THENL
     [USE_THEN "sel" MATCH_ACCEPT_TAC;
      USE_THEN "g2" MATCH_MP_TAC THEN USE_THEN "sel" MATCH_ACCEPT_TAC];
    ASM_SMT_TAC[]]);;

type_invention_error := false;;
