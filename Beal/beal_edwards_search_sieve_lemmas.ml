(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, part C1    *)
(* (the sieve): definitions and lemmas.                                      *)
(*                                                                           *)
(* The search (see the header of Beal/beal_edwards_search_sieve.ml) is       *)
(* organized for proof by inference as in Beal/pbeal_search_lemmas.ml (a     *)
(* sieve by residue classes with lemmas shared across rows), some of whose   *)
(* lemmas are used here. The OCaml functions are in                          *)
(* Beal/beal_edwards_search_sieve_tools.ml.                                  *)
(*                                                                           *)
(* A row is a number z, 0 < z <= 768 (the absolute value of the integer z of *)
(* the statement); the candidates are the y with y < 90001 (the absolute     *)
(* value of the integer y). By the signs there are three relations:          *)
(*   beal_edwards_search_sieve_ra z y: if 0 < y then every x with            *)
(*      z^5 + y^3 = x^2 gives a triple (-z,-y,x) of the list;                *)
(*   beal_edwards_search_sieve_rb z y: every x with x^2 + y^3 = z^5 gives a  *)
(*      triple (-z,y,x) of the list;                                         *)
(*   beal_edwards_search_sieve_rc z y: if 0 < y then every x with            *)
(*      x^2 + z^5 = y^3 gives a triple (z,-y,x) of the list.                 *)
(* BEAL_EDWARDS_SEARCH_SIEVE_FINAL obtains the statement C1 from the three   *)
(* statements pbeal_sv_upto (beal_edwards_search_sieve_row 90001 R) 769.     *)
(*                                                                           *)
(* The proof of a row is a tree of residue classes of the candidates, in a   *)
(* free predicate variable Q on the candidates:                              *)
(* - beal_edwards_search_sieve_cls n M c Q: Q holds for all y < n with       *)
(*   y MOD M = c. A class is split into the classes modulo M * q             *)
(*   (..._SPLIT, ..._CLSJ), is dead by a kill (..._DEAD), or is reduced to   *)
(*   its members (..._MEMBERS, ..._MEMJ_IN, ..._MEMJ_OUT).                   *)
(* - beal_edwards_search_sieve_kill m w Q: Q holds for all y with            *)
(*   y MOD m = w. A member is dead by such a fact (..._LEAFW).               *)
(* - The kills of a row come from one fact for each modulus,                 *)
(*   beal_edwards_search_sieve_ks m D Q: Q holds for all y with D (y MOD m)  *)
(*   (..._KK). For Q the relation of the row and D the set of the residues w *)
(*   for which the equation is impossible modulo m, given the residue a of   *)
(*   z^5, it is a theorem (..._KS_A, ..._KS_B, ..._KS_C); the membership of  *)
(*   a residue in D is proved from a list of the squares modulo m            *)
(*   (..._DA_INTRO, ..._DB_INTRO, ..._DC_INTRO, ..._RESL, ..._NONRES).       *)
(* - A candidate for which the equation has a solution is not dead: for it   *)
(*   the relation is proved from the root (..._EXC_A, ..._EXC_B, ..._EXC_C). *)
(*                                                                           *)
(* Constants are beal_edwards_search_sieve_..., theorems                     *)
(* BEAL_EDWARDS_SEARCH_SIEVE_.... Priority: num (integers are annotated).    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_search.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_sieve_kill = new_definition
 `beal_edwards_search_sieve_kill (m:num) (w:num) (Q:num->bool) <=>
    !y. y MOD m = w ==> Q y`;;

let beal_edwards_search_sieve_ks = new_definition
 `beal_edwards_search_sieve_ks (m:num) (D:num->bool) (Q:num->bool) <=>
    !y. D (y MOD m) ==> Q y`;;

let beal_edwards_search_sieve_cls = new_definition
 `beal_edwards_search_sieve_cls (n:num) (M:num) (c:num) (Q:num->bool) <=>
    !y. y < n /\ y MOD M = c ==> Q y`;;

let beal_edwards_search_sieve_clsj = new_definition
 `beal_edwards_search_sieve_clsj (n:num) (M:num) (q:num) (c:num)
                                (Q:num->bool) (j:num) <=>
    beal_edwards_search_sieve_cls n (M * q) (c + j * M) Q`;;

let beal_edwards_search_sieve_memj = new_definition
 `beal_edwards_search_sieve_memj (n:num) (M:num) (c:num) (Q:num->bool)
                                (j:num) <=>
    c + j * M < n ==> Q (c + j * M)`;;

let beal_edwards_search_sieve_all = new_definition
 `beal_edwards_search_sieve_all (n:num) (Q:num->bool) <=>
    !y. y < n ==> Q y`;;

let beal_edwards_search_sieve_row = new_definition
 `beal_edwards_search_sieve_row (n:num) (R:num->num->bool) (z:num) <=>
    0 < z ==> beal_edwards_search_sieve_all n (R z)`;;

let beal_edwards_search_sieve_resl = new_definition
 `beal_edwards_search_sieve_resl (m:num) (L:num list) <=>
    !x. MEM (x EXP 2 MOD m) L`;;

let beal_edwards_search_sieve_nonres = new_definition
 `beal_edwards_search_sieve_nonres (m:num) (t:num) <=>
    !x. ~(x EXP 2 MOD m = t)`;;

(* The three relations.                                                      *)

let beal_edwards_search_sieve_ra = new_definition
 `beal_edwards_search_sieve_ra (z:num) (y:num) <=>
    0 < y
    ==> !x. z EXP 5 + y EXP 3 = x EXP 2
            ==> MEM (-- &z:int,-- &y:int,&x:int) beal_edwards_search_squares`;;

let beal_edwards_search_sieve_rb = new_definition
 `beal_edwards_search_sieve_rb (z:num) (y:num) <=>
    !x. x EXP 2 + y EXP 3 = z EXP 5
        ==> MEM (-- &z:int,&y:int,&x:int) beal_edwards_search_squares`;;

let beal_edwards_search_sieve_rc = new_definition
 `beal_edwards_search_sieve_rc (z:num) (y:num) <=>
    0 < y
    ==> !x. x EXP 2 + z EXP 5 = y EXP 3
            ==> MEM (&z:int,-- &y:int,&x:int) beal_edwards_search_squares`;;

(* The residues w of a candidate that are impossible when z^5 has the        *)
(* residue a modulo m.                                                       *)

let beal_edwards_search_sieve_da = new_definition
 `beal_edwards_search_sieve_da (m:num) (a:num) (w:num) <=>
    beal_edwards_search_sieve_nonres m ((a + w EXP 3) MOD m)`;;

let beal_edwards_search_sieve_db = new_definition
 `beal_edwards_search_sieve_db (m:num) (a:num) (w:num) <=>
    ?t. t < m /\ (t + w EXP 3) MOD m = a /\
        beal_edwards_search_sieve_nonres m t`;;

let beal_edwards_search_sieve_dc = new_definition
 `beal_edwards_search_sieve_dc (m:num) (a:num) (w:num) <=>
    ?t. t < m /\ (t + a) MOD m = w EXP 3 MOD m /\
        beal_edwards_search_sieve_nonres m t`;;

(* ------------------------------------------------------------------------- *)
(* The tree of residue classes of the candidates.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_SPLIT = prove
 (`!n M q c Q.
        ~(q = 0)
        ==> pbeal_sv_upto (beal_edwards_search_sieve_clsj n M q c Q) q
        ==> beal_edwards_search_sieve_cls n M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_sieve_clsj;
              beal_edwards_search_sieve_cls] THEN
  ASM_SMT_TAC[MOD_MULT_MOD]);;

let BEAL_EDWARDS_SEARCH_SIEVE_CLSJ = prove
 (`!n M q c Q j M' t c'.
        M * q = M' ==> j * M = t ==> c + t = c'
        ==> beal_edwards_search_sieve_cls n M' c' Q
        ==> beal_edwards_search_sieve_clsj n M q c Q j`,
  ASM_SMT_TAC[beal_edwards_search_sieve_clsj]);;

let BEAL_EDWARDS_SEARCH_SIEVE_DEAD = prove
 (`!n M c m k w Q.
        m * k = M ==> c MOD m = w ==> beal_edwards_search_sieve_kill m w Q
        ==> beal_edwards_search_sieve_cls n M c Q`,
  ASM_SMT_TAC[beal_edwards_search_sieve_kill; beal_edwards_search_sieve_cls;
    MOD_MOD]);;

let BEAL_EDWARDS_SEARCH_SIEVE_MEMBERS = prove
 (`!n M c Q k.
        ~(M = 0) ==> n <= k * M
        ==> pbeal_sv_upto (beal_edwards_search_sieve_memj n M c Q) k
        ==> beal_edwards_search_sieve_cls n M c Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_sieve_memj;
              beal_edwards_search_sieve_cls] THEN
  DISCH_TAC THEN X_GEN_TAC `y:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y DIV M`) THEN
  MP_TAC(SPECL [`y:num`; `M:num`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c + y DIV M * M = y` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `k * M <= y DIV M * M` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC]);;

let BEAL_EDWARDS_SEARCH_SIEVE_MEMJ_IN = prove
 (`!n M c Q j t y.
        j * M = t ==> c + t = y ==> Q y
        ==> beal_edwards_search_sieve_memj n M c Q j`,
  ASM_SMT_TAC[beal_edwards_search_sieve_memj]);;

let BEAL_EDWARDS_SEARCH_SIEVE_MEMJ_OUT = prove
 (`!n M c Q j t y.
        j * M = t ==> c + t = y ==> n <= y
        ==> beal_edwards_search_sieve_memj n M c Q j`,
  ASM_SMT_TAC[beal_edwards_search_sieve_memj]);;

let BEAL_EDWARDS_SEARCH_SIEVE_ROOT = prove
 (`!n Q. beal_edwards_search_sieve_cls n 1 0 Q
         ==> beal_edwards_search_sieve_all n Q`,
  REWRITE_TAC[beal_edwards_search_sieve_cls;
              beal_edwards_search_sieve_all; MOD_1]);;

let BEAL_EDWARDS_SEARCH_SIEVE_ROW_INTRO = prove
 (`!n (R:num->num->bool) z.
        beal_edwards_search_sieve_all n (R z)
        ==> beal_edwards_search_sieve_row n R z`,
  SIMP_TAC[beal_edwards_search_sieve_row]);;

let BEAL_EDWARDS_SEARCH_SIEVE_ROW_ZERO = prove
 (`!n (R:num->num->bool). beal_edwards_search_sieve_row n R 0`,
  REWRITE_TAC[beal_edwards_search_sieve_row; LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Kills of members and classes from the fact of a modulus.                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_LEAFW = prove
 (`!m w n Q. n MOD m = w ==> beal_edwards_search_sieve_kill m w Q
             ==> Q (NUMERAL n)`,
  REWRITE_TAC[NUMERAL; beal_edwards_search_sieve_kill] THEN MESON_TAC[]);;

let BEAL_EDWARDS_SEARCH_SIEVE_KK = prove
 (`!m (D:num->bool) w Q.
        D w ==> beal_edwards_search_sieve_ks m D Q
        ==> beal_edwards_search_sieve_kill m w Q`,
  ASM_SMT_TAC[beal_edwards_search_sieve_ks; beal_edwards_search_sieve_kill]);;

(* ------------------------------------------------------------------------- *)
(* Squares modulo m.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_RESL = prove
 (`!m L. ~(m = 0) ==> pbeal_sv_upto (pbeal_sv_resb m 2 L) m
         ==> beal_edwards_search_sieve_resl m L`,
  ASM_SMT_TAC[pbeal_sv_upto; pbeal_sv_resb; beal_edwards_search_sieve_resl;
    MOD_EXP_MOD]);;

let BEAL_EDWARDS_SEARCH_SIEVE_NONRES = prove
 (`!m L t. beal_edwards_search_sieve_resl m L ==> ~MEM t L
           ==> beal_edwards_search_sieve_nonres m t`,
  ASM_SMT_TAC[beal_edwards_search_sieve_resl;
    beal_edwards_search_sieve_nonres]);;

(* ------------------------------------------------------------------------- *)
(* Residues of sums.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_MOD_ADD = prove
 (`!x y m. (x MOD m + y) MOD m = (x + y) MOD m /\
           (x + y MOD m) MOD m = (x + y) MOD m`,
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let BEAL_EDWARDS_SEARCH_SIEVE_CANCEL = prove
 (`!m x t s. t < m /\ (x + s) MOD m = (t + s) MOD m ==> x MOD m = t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x == t) (mod m)` MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!s x y m:num. (x + s == y + s) (mod m) ==> (x == y) (mod m)`) THEN
    EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[CONG];
    ASM_SIMP_TAC[CONG; MOD_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The dead residues of the three relations, on numerals.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_DA_INTRO = prove
 (`!m a w b t.
        w EXP 3 MOD m = b ==> (a + b) MOD m = t
        ==> beal_edwards_search_sieve_nonres m t
        ==> beal_edwards_search_sieve_da m a w`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SIEVE_MOD_ADD;
    beal_edwards_search_sieve_da]);;

let BEAL_EDWARDS_SEARCH_SIEVE_DB_INTRO = prove
 (`!m a w b t.
        w EXP 3 MOD m = b ==> t < m ==> (t + b) MOD m = a
        ==> beal_edwards_search_sieve_nonres m t
        ==> beal_edwards_search_sieve_db m a w`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SIEVE_MOD_ADD;
    beal_edwards_search_sieve_db]);;

let BEAL_EDWARDS_SEARCH_SIEVE_DC_INTRO = prove
 (`!m a w b t.
        w EXP 3 MOD m = b ==> t < m ==> (t + a) MOD m = b
        ==> beal_edwards_search_sieve_nonres m t
        ==> beal_edwards_search_sieve_dc m a w`,
  ASM_SMT_TAC[beal_edwards_search_sieve_dc]);;

(* ------------------------------------------------------------------------- *)
(* The fact of a modulus holds for the relation of a row.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_KS_A = prove
 (`!m a z. z EXP 5 MOD m = a
           ==> beal_edwards_search_sieve_ks m
                 (beal_edwards_search_sieve_da m a)
                 (beal_edwards_search_sieve_ra z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_edwards_search_sieve_ks; beal_edwards_search_sieve_da;
              beal_edwards_search_sieve_ra;
              beal_edwards_search_sieve_nonres] THEN
  X_GEN_TAC `y:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SIEVE_MOD_ADD; MOD_EXP_MOD]);;

let BEAL_EDWARDS_SEARCH_SIEVE_KS_B = prove
 (`!m a z. z EXP 5 MOD m = a
           ==> beal_edwards_search_sieve_ks m
                 (beal_edwards_search_sieve_db m a)
                 (beal_edwards_search_sieve_rb z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_edwards_search_sieve_ks; beal_edwards_search_sieve_db;
              beal_edwards_search_sieve_rb;
              beal_edwards_search_sieve_nonres] THEN
  X_GEN_TAC `y:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SIEVE_CANCEL; MOD_ADD_MOD; MOD_EXP_MOD]);;

let BEAL_EDWARDS_SEARCH_SIEVE_KS_C = prove
 (`!m a z. z EXP 5 MOD m = a
           ==> beal_edwards_search_sieve_ks m
                 (beal_edwards_search_sieve_dc m a)
                 (beal_edwards_search_sieve_rc z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[beal_edwards_search_sieve_ks; beal_edwards_search_sieve_dc;
              beal_edwards_search_sieve_rc;
              beal_edwards_search_sieve_nonres] THEN
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SIEVE_CANCEL;
    BEAL_EDWARDS_SEARCH_SIEVE_MOD_ADD; MOD_EXP_MOD]);;

(* ------------------------------------------------------------------------- *)
(* The candidates with a solution, and the candidate 0.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_EXC_A = prove
 (`!z y x0.
        z EXP 5 + y EXP 3 = x0 EXP 2
        ==> MEM (-- &z:int,-- &y:int,&x0:int) beal_edwards_search_squares
        ==> beal_edwards_search_sieve_ra z y`,
  ASM_SMT_TAC[beal_edwards_search_sieve_ra; EXP_MONO_EQ]);;

let BEAL_EDWARDS_SEARCH_SIEVE_EXC_B = prove
 (`!z y x0.
        x0 EXP 2 + y EXP 3 = z EXP 5
        ==> MEM (-- &z:int,&y:int,&x0:int) beal_edwards_search_squares
        ==> beal_edwards_search_sieve_rb z y`,
  ASM_SMT_TAC[beal_edwards_search_sieve_rb; EQ_ADD_RCANCEL; EXP_MONO_EQ]);;

let BEAL_EDWARDS_SEARCH_SIEVE_EXC_C = prove
 (`!z y x0.
        x0 EXP 2 + z EXP 5 = y EXP 3
        ==> MEM (&z:int,-- &y:int,&x0:int) beal_edwards_search_squares
        ==> beal_edwards_search_sieve_rc z y`,
  ASM_SMT_TAC[beal_edwards_search_sieve_rc; EQ_ADD_RCANCEL; EXP_MONO_EQ]);;

let BEAL_EDWARDS_SEARCH_SIEVE_ZERO_A = prove
 (`!z. beal_edwards_search_sieve_ra z 0`,
  REWRITE_TAC[beal_edwards_search_sieve_ra; LT_REFL]);;

let BEAL_EDWARDS_SEARCH_SIEVE_ZERO_C = prove
 (`!z. beal_edwards_search_sieve_rc z 0`,
  REWRITE_TAC[beal_edwards_search_sieve_rc; LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* From the three statements of the search to the statement C1.              *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SIEVE_FINAL = prove
 (`pbeal_sv_upto
     (beal_edwards_search_sieve_row 90001 beal_edwards_search_sieve_ra)
     769 /\
   pbeal_sv_upto
     (beal_edwards_search_sieve_row 90001 beal_edwards_search_sieve_rb)
     769 /\
   pbeal_sv_upto
     (beal_edwards_search_sieve_row 90001 beal_edwards_search_sieve_rc)
     769
   ==> !(z:int) (y:int) (x:int).
        ~(z = &0) /\ abs z <= &768 /\ abs y <= &90000 /\ &0 <= x /\
        z pow 5 + y pow 3 + x pow 2 = &0
        ==> MEM (z,y,x) beal_edwards_search_squares`,
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_sieve_row;
              beal_edwards_search_sieve_all; beal_edwards_search_sieve_ra;
              beal_edwards_search_sieve_rb; beal_edwards_search_sieve_rc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A")
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "C"))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x0:num. x:int = &x0` (X_CHOOSE_THEN `x0:num` SUBST_ALL_TAC)
  THENL [ASM_MESON_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `z0:num` SUBST_ALL_TAC)
   (SPEC `z:int` INT_IMAGE) THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `y0:num` SUBST_ALL_TAC)
   (SPEC `y:int` INT_IMAGE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_ABS_NEG; INT_ABS_NUM; INT_NEG_EQ_0; INT_OF_NUM_EQ; INT_OF_NUM_LE;
    INT_POW_NEG; ARITH; INT_OF_NUM_POW;
    INT_ARITH `(--a + --b + c:int = &0 <=> a + b = c) /\
               (--a + b + c:int = &0 <=> c + b = a) /\
               (a + --b + c:int = &0 <=> c + a = b)`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_ADD; INT_OF_NUM_EQ]) THEN
  SUBGOAL_THEN `z0 < 769 /\ 0 < z0 /\ y0 < 90001` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC; ASM_ARITH_TAC; ALL_TAC; ASM_ARITH_TAC; ALL_TAC;
    ASM_ARITH_TAC; ALL_TAC]
  THENL
   [UNDISCH_TAC `z0 EXP 5 + y0 EXP 3 + x0 EXP 2 = 0` THEN
    ASM_REWRITE_TAC[ADD_EQ_0; EXP_EQ_0];
    ASM_SMT_TAC[EXP_EQ_0];
    ASM_SMT_TAC[];
    ASM_CASES_TAC `y0 = 0` THENL
     [ASM_SMT_TAC[ARITH];
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;
