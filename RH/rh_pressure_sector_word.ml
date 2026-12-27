(* ========================================================================= *)
(* Degree words: n copies of a degree with prescribed total d. A word over   *)
(* a degree tuple resolves into its two blocks, and a word over functions    *)
(* resolves into one word per axis.                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The degrees are a type D with an operation op:D->D->D; the theorems    *)
(*    assume monoidal op (commutative, associative, with neutral op as       *)
(*    zero), and the sums of n letters are iterate op over the set of the i  *)
(*    with i < n.                                                            *)
(*  - The words of length n and total d are the set                          *)
(*      rh_graded_word op n d                                                *)
(*    of the functions w:num->D with total d over i < n and w i = neutral op *)
(*    for n <= i (so that words are determined by their n letters,           *)
(*    RH_GRADED_WORD_EXT). For D = num, op is (+) and the set is described   *)
(*    by RH_GRADED_WORD_NUM.                                                 *)
(*  - A degree tuple has the type (X->num)#(I->num) with the operation       *)
(*    rh_graded_deg_add (componentwise addition); its components are         *)
(*    functions to num, of finite support where finiteness matters           *)
(*    (RH_GRADED_WORD_FINITE_DEG). The pair and pointwise operations are     *)
(*    rh_graded_prod_op op1 op2 and rh_graded_fun_op op.                     *)
(*  - These operations are monoidal: RH_GRADED_PROD_OP_MONOIDAL,             *)
(*    RH_GRADED_FUN_OP_MONOIDAL and RH_GRADED_DEG_ADD_MONOIDAL (with the     *)
(*    neutral elements).                                                     *)
(*  - RH_GRADED_WORD_LE: a letter is below the total, in the form: d is      *)
(*    a i plus something; RH_GRADED_WORD_LE_NUM is the case of num.          *)
(*  - The sets of words are finite for d:num and for a degree tuple d of     *)
(*    finite support: RH_GRADED_WORD_FINITE_NUM and                          *)
(*    RH_GRADED_WORD_FINITE_DEG.                                             *)
(*  - The two resolutions are stated as equivalences of membership           *)
(*    (RH_GRADED_WORD_PROD, RH_GRADED_WORD_FUN): w is a word over pairs iff  *)
(*    FST o w and SND o w are words, and a word over functions iff           *)
(*    \i. w i j is a word for every j. The axes range over the whole type J  *)
(*    (no finiteness needed: functions J -> D are not required to have       *)
(*    finite support).                                                       *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Words, and the operations on pairs and functions.                         *)
(* ------------------------------------------------------------------------- *)

let rh_graded_word = new_definition
 `rh_graded_word (op:D->D->D) (n:num) (d:D) =
        {w:num->D | (!i. n <= i ==> w i = neutral op) /\
                    iterate op {i | i < n} w = d}`;;

let rh_graded_prod_op = new_definition
 `rh_graded_prod_op (op1:D->D->D) (op2:E->E->E) (a:D#E) (b:D#E) =
        (op1 (FST a) (FST b),op2 (SND a) (SND b))`;;

let rh_graded_fun_op = new_definition
 `rh_graded_fun_op (op:D->D->D) (f:J->D) (g:J->D) = \j. op (f j) (g j)`;;

let rh_graded_deg_add = new_definition
 `rh_graded_deg_add (a:(X->num)#(I->num)) (b:(X->num)#(I->num)) =
        rh_graded_prod_op (rh_graded_fun_op (+)) (rh_graded_fun_op (+)) a b`;;

let RH_GRADED_WORD_NUM = prove
 (`!n d. rh_graded_word (+) n d =
         {w | (!i. n <= i ==> w i = 0) /\ nsum {i | i < n} w = d}`,
  REWRITE_TAC[rh_graded_word; NEUTRAL_ADD; nsum]);;

(* The operations on pairs, functions and degree tuples are monoidal.        *)

let RH_GRADED_NEUTRAL_UNIQUE = prove
 (`!(op:D->D->D) e. (!y. op e y = y /\ op y e = y) ==> neutral op = e`,
  ASM_SMT_TAC[neutral]);;

let RH_GRADED_PROD_OP_MONOIDAL = prove
 (`!(op1:D->D->D) (op2:E->E->E).
        monoidal op1 /\ monoidal op2
        ==> monoidal (rh_graded_prod_op op1 op2) /\
            neutral (rh_graded_prod_op op1 op2) = (neutral op1,neutral op2)`,
  ASM_SMT_TAC[RH_GRADED_NEUTRAL_UNIQUE; rh_graded_prod_op; monoidal]);;

let RH_GRADED_FUN_OP_MONOIDAL = prove
 (`!op:D->D->D.
        monoidal op
        ==> monoidal (rh_graded_fun_op op:(J->D)->(J->D)->(J->D)) /\
            neutral (rh_graded_fun_op op:(J->D)->(J->D)->(J->D)) =
            (\j. neutral op)`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MONOIDAL_AC) THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_NEUTRAL_UNIQUE; rh_graded_fun_op; FUN_EQ_THM];
    ASM_SIMP_TAC[monoidal; rh_graded_fun_op; FUN_EQ_THM]]);;

let RH_GRADED_DEG_ADD_MONOIDAL = prove
 (`rh_graded_deg_add:(X->num)#(I->num)->(X->num)#(I->num)->(X->num)#(I->num) =
   rh_graded_prod_op (rh_graded_fun_op (+)) (rh_graded_fun_op (+)) /\
   monoidal (rh_graded_deg_add:(X->num)#(I->num)->(X->num)#(I->num)->
                               (X->num)#(I->num)) /\
   neutral (rh_graded_deg_add:(X->num)#(I->num)->(X->num)#(I->num)->
                              (X->num)#(I->num)) =
   ((\x. 0),(\i. 0))`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_graded_deg_add]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_GRADED_PROD_OP_MONOIDAL; RH_GRADED_FUN_OP_MONOIDAL; MONOIDAL_ADD;
    NEUTRAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Extensionality, letters below the total, finiteness.                      *)
(* ------------------------------------------------------------------------- *)

let RH_GRADED_WORD_EXT = prove
 (`!(op:D->D->D) n d a b.
        a IN rh_graded_word op n d /\ b IN rh_graded_word op n d /\
        (!i. i < n ==> a i = b i)
        ==> a = b`,
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let RH_GRADED_WORD_LE = prove
 (`!(op:D->D->D) n d a i.
        monoidal op /\ a IN rh_graded_word op n d /\ i < n
        ==> ?c. op (a i) c = d`,
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN ASM_SMT_TAC[ITERATE_DELETE;
    FINITE_NUMSEG_LT]);;

let RH_GRADED_WORD_LE_NUM = prove
 (`!n d a i. a IN rh_graded_word (+) n d /\ i < n ==> a i <= d`,
  REWRITE_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM] THEN ASM_SMT_TAC[NSUM_DELETE;
    FINITE_NUMSEG_LT]);;

let RH_GRADED_WORD_FINITE_NUM = prove
 (`!n d. FINITE(rh_graded_word (+) n d)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{w:num->num | (!i. i IN {j | j < n} ==> w i IN {k | k <= d}) /\
                            (!i. ~(i IN {j | j < n}) ==> w i = 0)}` THEN
  SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM;
    NOT_LT] THEN
  X_GEN_TAC `w:num->num` THEN DISCH_TAC THEN
  ASM_MESON_TAC[RH_GRADED_WORD_LE_NUM; RH_GRADED_WORD_NUM; IN_ELIM_THM]);;

let RH_GRADED_ITERATE_PROD = prove
 (`!(op1:D->D->D) (op2:E->E->E) (s:K->bool) w.
        monoidal op1 /\ monoidal op2 /\ FINITE s
        ==> iterate (rh_graded_prod_op op1 op2) s w =
            (iterate op1 s (FST o w),iterate op2 s (SND o w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC_ALL RH_GRADED_PROD_OP_MONOIDAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[MATCH_MP ITERATE_CLAUSES (ASSUME `monoidal (op1:D->D->D)`);
               MATCH_MP ITERATE_CLAUSES (ASSUME `monoidal (op2:E->E->E)`);
               MATCH_MP ITERATE_CLAUSES
                 (ASSUME `monoidal (rh_graded_prod_op (op1:D->D->D)
                                     (op2:E->E->E))`);
               o_THM; rh_graded_prod_op]);;

let RH_GRADED_ITERATE_FUN = prove
 (`!(op:D->D->D) (s:K->bool) (w:K->J->D).
        monoidal op /\ FINITE s
        ==> iterate (rh_graded_fun_op op) s w =
            \j. iterate op s (\i. w i j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPEC `op:D->D->D` (INST_TYPE [`:J`,`:J`] RH_GRADED_FUN_OP_MONOIDAL)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; rh_graded_fun_op]);;

let RH_GRADED_TRANSFORM_ITERATE_COMPONENTS = prove
 (`!(s:K->bool) (w:K->(X->num)#(I->num)).
        FINITE s
        ==> iterate rh_graded_deg_add s w =
            ((\x. nsum s (\i. FST (w i) x)),(\j. nsum s (\i. SND (w i) j)))`,
  ASM_SIMP_TAC[RH_GRADED_FUN_OP_MONOIDAL; MONOIDAL_ADD; RH_GRADED_DEG_ADD_MONOIDAL;
    RH_GRADED_ITERATE_PROD; RH_GRADED_ITERATE_FUN; nsum; o_THM]);;

let RH_GRADED_WORD_PROD = prove
 (`!(op1:D->D->D) (op2:E->E->E) n d w.
        monoidal op1 /\ monoidal op2
        ==> (w IN rh_graded_word (rh_graded_prod_op op1 op2) n d <=>
             (FST o w) IN rh_graded_word op1 n (FST d) /\
             (SND o w) IN rh_graded_word op2 n (SND d))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_ITERATE_PROD;
               FINITE_NUMSEG_LT; RH_GRADED_PROD_OP_MONOIDAL] THEN
  ASM_SMT_TAC[o_THM]);;

let RH_GRADED_WORD_FUN = prove
 (`!(op:D->D->D) n (d:J->D) w.
        monoidal op
        ==> (w IN rh_graded_word (rh_graded_fun_op op) n d <=>
             !j. (\i. w i j) IN rh_graded_word op n (d j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `op:D->D->D` (INST_TYPE [`:J`,`:J`] RH_GRADED_FUN_OP_MONOIDAL)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_ITERATE_FUN;
               FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[]);;

let RH_GRADED_WORD_FINITE_FUN = prove
 (`!n (e:X->num).
        FINITE {x | ~(e x = 0)}
        ==> FINITE(rh_graded_word (rh_graded_fun_op (+)) n e)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {x:X | ~(e x = 0)}` THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{w:num->X->num |
       (!i. i IN {i | i < n}
            ==> w i IN {g | (!x. x IN S ==> g x IN {k | k <= nsum S e}) /\
                            (!x. ~(x IN S) ==> g x = 0)}) /\
       (!i. ~(i IN {i | i < n}) ==> w i = (\x. 0))}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT; FINITE_NUMSEG_LE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:num->X->num` THEN
  SIMP_TAC[RH_GRADED_WORD_FUN; MONOIDAL_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i x. i < n ==> (w:num->X->num) i x <= e x` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_LE_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_LT] THEN CONJ_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THENL
     [ASM_SMT_TAC[NSUM_DELETE];
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:X`]) THEN
      UNDISCH_TAC `~((x:X) IN S)` THEN EXPAND_TAC "S" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN
    ASM_SIMP_TAC[rh_graded_word; IN_ELIM_THM; NEUTRAL_ADD]]);;

let RH_GRADED_WORD_FINITE_DEG = prove
 (`!n (d:(X->num)#(I->num)).
        FINITE {x | ~(FST d x = 0)} /\ FINITE {i | ~(SND d i = 0)}
        ==> FINITE(rh_graded_word rh_graded_deg_add n d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_GRADED_DEG_ADD_MONOIDAL] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\p:(num->X->num)#(num->I->num). \i. FST p i,SND p i)
                (rh_graded_word (rh_graded_fun_op (+)) n (FST d) CROSS
                 rh_graded_word (rh_graded_fun_op (+)) n (SND d))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; RH_GRADED_WORD_FINITE_FUN; SUBSET; IN_IMAGE;
    EXISTS_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[RH_GRADED_WORD_PROD; RH_GRADED_FUN_OP_MONOIDAL; MONOIDAL_ADD; o_THM]);;
