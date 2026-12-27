(* ========================================================================= *)
(* Spanning by correction terms. For a spanning problem (times t on a cell   *)
(* set, speeds a <= b, B chunks, m, k = 4 m B, the finite set of template    *)
(* terms obeying the degree bounds) a family assigns a matrix to every       *)
(* window test; it is good at log cost n when an integral combination of     *)
(* the correction terms with coefficients of absolute value at most 2^n      *)
(* represents it modulo the error subgroup (full credit m, plus slow         *)
(* displacement, both of degree 2k) for every test. Every fast coefficient   *)
(* of degree in [k, 2k), with or without a trailing bit, is good at cost 3k  *)
(* (RH_CLOCK_WINDOW_PROBLEM_GOOD_FAST).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_clock_window_credit.ml and the files it loads). Rings     *)
(* are srings r:R sring, the cells a finite set c:C->bool, letters           *)
(* rh_clock_letter with the alphabet rh_clock_letters B, terms the record    *)
(* type rh_clock_window_term with rh_clock_window_term B e.                  *)
(*  - A spanning problem is the bare data t a b B m k terms with the         *)
(*    predicate rh_clock_window_problem c t a b B m k terms; its first       *)
(*    conjunct is FINITE c, the span condition is for cells in c, and the    *)
(*    last conjunct says that terms is the set of the valid terms with       *)
(*    rh_clock_window_term_bounds B m k.                                     *)
(*  - A test is taken at a ring type R, the type variable of the srings: it  *)
(*    is r:R sring, the letter matrices TT and a pot gr with                 *)
(*    rh_clock_window_problem_test r c t a b m B TT gr. The test asks TT x   *)
(*    to be a matrix over c and the TT x to commute for ALL letters x of     *)
(*    the type rh_clock_letter, not only for those of the alphabet (the      *)
(*    window lemmas of RH/rh_clock_window_cancellation.ml and                *)
(*    RH/rh_clock_window_slope.ml are stated so);                            *)
(*    RH/rh_clock_window_template.ml extends an assignment given on the      *)
(*    alphabet by the zero matrix.                                           *)
(*  - A family (a matrix for each test) is a function                        *)
(*    f:R sring->(rh_clock_letter->C->C->R)->C->C->R of the ring and the     *)
(*    letters (the families used depend on the test through r and TT only);  *)
(*    pointwise operations of families are lambdas.                          *)
(*  - The error subgroup is rh_clock_window_problem_err r c t a m k gr, the  *)
(*    set of sums x + y with x of grade (2k, m) and y of grade (2k, 0) of    *)
(*    slow displacement at speed a.                                          *)
(*  - Good at cost n is                                                      *)
(*    rh_clock_window_problem_good c t a b B m k terms n f, polymorphic in   *)
(*    R through f; the coefficient cf e times a matrix is                    *)
(*    rh_clock_matrix_smul r c (sring_of_int r (cf e)) and the sum over the  *)
(*    terms is sring_sum in the matrix sring, as in                          *)
(*    rh_clock_window_has_template. One conjunct says that f maps every      *)
(*    test to a matrix over c.                                               *)
(*  - The trailing bit is rh_clock_window_problem_tail_bit c extra.          *)
(*  - RH_CLOCK_WINDOW_SERIES_COEFF_EMPTY_ITERATE_D is stated with ITER.      *)
(* Auxiliary: window slots (rh_clock_window_span_slots), batches, the block  *)
(* expressions (rh_clock_window_span_block) and their lemmas                 *)
(* RH_CLOCK_WINDOW_SPAN_...; 2 m B is written out. Theorems assume the       *)
(* problem predicate where the proof uses the problem.                       *)
(*                                                                           *)
(* Priority: prioritize_real (times and speeds); naturals are typed.         *)
(* ========================================================================= *)
(* Pruned for this repository: 58 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_window_credit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The spanning problem and its tests.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_problem = new_definition
 `rh_clock_window_problem (c:C->bool) (t:C->real) (a:real) (b:real)
                          (B:num) (m:num) (k:num)
                          (terms:rh_clock_window_term->bool) <=>
    FINITE c /\
    &0 < a /\ a <= b /\ 0 < m /\ 0 < k /\ k = 2 * (2 * m * B) /\
    (!i j. i IN c /\ j IN c ==> t i - t j < &(2 * m * B) * b) /\
    FINITE terms /\
    (!e. e IN terms <=>
         rh_clock_window_term B e /\ rh_clock_window_term_bounds B m k e)`;;

let rh_clock_window_problem_test = new_definition
 `rh_clock_window_problem_test (r:R sring) (c:C->bool) (t:C->real)
                               (a:real) (b:real) (m:num) (B:num)
                               (TT:rh_clock_letter->C->C->R)
                               (gr:num->num->(C->C->R)->bool) <=>
    (!x. TT x IN rh_clock_matrix r c) /\
    (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
           rh_clock_matrix_mul r c (TT y) (TT x)) /\
    rh_clock_pot r c gr /\
    (?chunk lo mid hi pool.
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool)`;;

(* ------------------------------------------------------------------------- *)
(* Errors and good families.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_problem_err = new_definition
 `rh_clock_window_problem_err (r:R sring) (c:C->bool) (t:C->real) (a:real)
                              (m:num) (k:num)
                              (gr:num->num->(C->C->R)->bool) =
    {rh_clock_matrix_add r c x y | x,y |
       x IN gr (2 * k) m /\ y IN gr (2 * k) 0 /\
       y IN rh_clock_window_slope r c rh_clock_window_side_slow t a (2 * k)}`;;

let rh_clock_window_problem_good = new_definition
 `rh_clock_window_problem_good (c:C->bool) (t:C->real) (a:real) (b:real)
                               (B:num) (m:num) (k:num)
                               (terms:rh_clock_window_term->bool) (n:num)
                               (f:R sring->(rh_clock_letter->C->C->R)->C->C->R) <=>
    ?cf:rh_clock_window_term->int.
      (!e. num_of_int(abs(cf e)) <= 2 EXP n) /\
      (!r TT gr.
         rh_clock_window_problem_test r c t a b m B TT gr
         ==> f r TT IN rh_clock_matrix r c /\
             rh_clock_matrix_add r c (f r TT)
               (rh_clock_matrix_neg r c
                  (sring_sum (rh_clock_matrix_sring r c) terms
                     (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e))
                            (rh_clock_window_term_eval r c t a b TT e)))) IN
             rh_clock_window_problem_err r c t a m k gr)`;;

let rh_clock_window_problem_tail_bit = new_definition
 `rh_clock_window_problem_tail_bit (c:C->bool) (extra:bool) (r:R sring)
                                   (TT:rh_clock_letter->C->C->R) =
    if extra then TT rh_clock_letter_bit else rh_clock_matrix_one r c`;;

(* ------------------------------------------------------------------------- *)
(* Iterated derivatives at the empty multiset.                               *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SERIES_COEFF_EMPTY_ITERATE_D = prove
 (`!n (x:A) (f:(A->num)->R).
        rh_clock_window_series_coeff rh_clock_window_mset_empty
          (ITER n (rh_clock_window_series_d x) f) =
        rh_clock_window_series_coeff (rh_clock_window_mset_replicate n x) f`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER_ALT; rh_clock_window_mset_replicate; rh_clock_window_mset_empty;
                COND_ID];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[ITER_ALT; RH_CLOCK_WINDOW_SERIES_COEFF_D;
      RH_CLOCK_WINDOW_MULTISET_CLAUSES] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[rh_clock_window_mset_replicate; rh_clock_window_mset_cons; FUN_EQ_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Tests and the calculus of good families.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_PROBLEM_K_EQ = prove
 (`!(c:C->bool) t a b B m k terms.
        rh_clock_window_problem c t a b B m k terms
        ==> k = 2 * (2 * m * B)`,
  SIMP_TAC[rh_clock_window_problem]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: the error subgroup, scalar multiples of matrices by     *)
(* integers and sums of correction terms.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SPAN_SLOPE = prove
 (`!(r:R sring) (c:C->bool) side t u n.
        rh_clock_matrix_zero r c IN rh_clock_window_slope r c side t u n /\
        (!x y. x IN rh_clock_window_slope r c side t u n /\
               y IN rh_clock_window_slope r c side t u n
               ==> rh_clock_matrix_add r c x y IN
                   rh_clock_window_slope r c side t u n) /\
        (!x. x IN rh_clock_window_slope r c side t u n
             ==> rh_clock_matrix_neg r c x IN
                 rh_clock_window_slope r c side t u n)`,
  REPEAT GEN_TAC THEN SIMP_TAC[rh_clock_window_slope; IN_ELIM_THM; RH_CLOCK_MATRIX_OPS_IN] THEN
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; SRING_ADD_LZERO; SRING_0; SRING_NEG_0]);;

let RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC =
  REWRITE_TAC[GSYM(MATCH_MP RH_CLOCK_MATRIX_SRING (ASSUME `FINITE (c:C->bool)`))];;

let RH_CLOCK_WINDOW_SPAN_POT_IN = prove
 (`!(r:R sring) (c:C->bool) gr d h z.
        rh_clock_pot r c gr /\ z IN gr d h ==> z IN rh_clock_matrix r c`,
  REWRITE_TAC[rh_clock_pot; SUBSET] THEN MESON_TAC[]);;

let RH_CLOCK_WINDOW_SPAN_POT_TAC d h =
  MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_POT_IN THEN
  MAP_EVERY EXISTS_TAC [`gr:num->num->(C->C->R)->bool`; d; h] THEN
  ASM_REWRITE_TAC[];;

let RH_CLOCK_WINDOW_SPAN_ERR = prove
 (`!(r:R sring) (c:C->bool) t a m k gr.
        FINITE c /\ rh_clock_pot r c gr
        ==> rh_clock_window_problem_err r c t a m k gr SUBSET
            rh_clock_matrix r c /\
            rh_clock_matrix_zero r c IN rh_clock_window_problem_err r c t a m k gr /\
            (!x y. x IN rh_clock_window_problem_err r c t a m k gr /\
                   y IN rh_clock_window_problem_err r c t a m k gr
                   ==> rh_clock_matrix_add r c x y IN
                       rh_clock_window_problem_err r c t a m k gr) /\
            (!x. x IN rh_clock_window_problem_err r c t a m k gr
                 ==> rh_clock_matrix_neg r c x IN
                     rh_clock_window_problem_err r c t a m k gr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_pot]) THEN
  MP_TAC(SPECL [`r:R sring`; `c:C->bool`; `rh_clock_window_side_slow`;
                `t:C->real`; `a:real`; `2 * k`] RH_CLOCK_WINDOW_SPAN_SLOPE) THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_problem_err; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_OPS_IN];
    MAP_EVERY EXISTS_TAC [`rh_clock_matrix_zero r c:C->C->R`;
                          `rh_clock_matrix_zero r c:C->C->R`] THEN
    ASM_REWRITE_TAC[] THEN RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
    SIMP_TAC[SRING_ADD_LZERO; SRING_0];
    MAP_EVERY X_GEN_TAC [`z1:C->C->R`; `z2:C->C->R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x1:C->C->R` (X_CHOOSE_THEN `y1:C->C->R` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `x2:C->C->R` (X_CHOOSE_THEN `y2:C->C->R` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`rh_clock_matrix_add (r:R sring) (c:C->bool) (x1:C->C->R) x2`;
      `rh_clock_matrix_add (r:R sring) (c:C->bool) (y1:C->C->R) y2`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(x1:C->C->R) IN rh_clock_matrix r c /\ x2 IN rh_clock_matrix r c /\
                  y1 IN rh_clock_matrix r c /\ y2 IN rh_clock_matrix r c`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN SIMP_TAC[SRING_ADD_AC; SRING_ADD];
    X_GEN_TAC `z1:C->C->R` THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:C->C->R` (X_CHOOSE_THEN `y1:C->C->R`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`rh_clock_matrix_neg (r:R sring) (c:C->bool) (x1:C->C->R)`;
      `rh_clock_matrix_neg (r:R sring) (c:C->bool) (y1:C->C->R)`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(x1:C->C->R) IN rh_clock_matrix r c /\ y1 IN rh_clock_matrix r c`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN SIMP_TAC[SRING_NEG_ADD]]);;

let RH_CLOCK_WINDOW_SPAN_SMUL_TAC =
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; lhs w; rhs w]
                                 RH_CLOCK_MATRIX_EQ)) THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL; SRING_OF_INT; RH_CLOCK_MATRIX_OPS_IN] THEN
  DISCH_THEN(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY; RH_CLOCK_MATRIX_APPLY] THEN
  SUBGOAL_THEN `(M:C->C->R) i j IN sring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_CLOCK_MATRIX_IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[SRING_OF_INT_ADD; SRING_OF_INT_NEG; SRING_OF_INT_0; SRING_OF_INT_1;
               SRING_ADD_RDISTRIB; SRING_MUL_LNEG; SRING_MUL_LZERO; SRING_MUL_LID;
               SRING_OF_INT];;

let RH_CLOCK_WINDOW_SPAN_SMUL_ADD = prove
 (`!(r:R sring) (c:C->bool) M x y.
        M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c (sring_of_int r (x + y)) M =
            rh_clock_matrix_add r c (rh_clock_matrix_smul r c (sring_of_int r x) M)
                                    (rh_clock_matrix_smul r c (sring_of_int r y) M)`,
  RH_CLOCK_WINDOW_SPAN_SMUL_TAC);;

let RH_CLOCK_WINDOW_SPAN_SMUL_NEG = prove
 (`!(r:R sring) (c:C->bool) M x.
        M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c (sring_of_int r (--x)) M =
            rh_clock_matrix_neg r c (rh_clock_matrix_smul r c (sring_of_int r x) M)`,
  RH_CLOCK_WINDOW_SPAN_SMUL_TAC);;

let RH_CLOCK_WINDOW_SPAN_SMUL_0 = prove
 (`!(r:R sring) (c:C->bool) M.
        M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c (sring_of_int r (&0)) M =
            rh_clock_matrix_zero r c`,
  RH_CLOCK_WINDOW_SPAN_SMUL_TAC);;

let RH_CLOCK_WINDOW_SPAN_SMUL_1 = prove
 (`!(r:R sring) (c:C->bool) M.
        M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c (sring_of_int r (&1)) M = M`,
  RH_CLOCK_WINDOW_SPAN_SMUL_TAC);;

let RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN = prove
 (`!(r:R sring) (c:C->bool) t a b TT e.
        rh_clock_window_term_eval r c t a b TT e IN rh_clock_matrix r c`,
  REWRITE_TAC[rh_clock_window_term_eval; RH_CLOCK_MATRIX_OPS_IN]);;

let RH_CLOCK_WINDOW_SPAN_TEST = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT gr.
        rh_clock_window_problem_test r c t a b m B TT gr
        ==> rh_clock_pot r c gr /\ (!x. TT x IN rh_clock_matrix r c)`,
  SIMP_TAC[rh_clock_window_problem_test]);;

let RH_CLOCK_WINDOW_SPAN_GOOD_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`r:R sring`; `TT:rh_clock_letter->C->C->R`;
                       `gr:num->num->(C->C->R)->bool`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (c:C->bool) /\ FINITE (terms:rh_clock_window_term->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST) THEN
  MP_TAC(SPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `m:num`; `k:num`;
                `gr:num->num->(C->C->R)->bool`] RH_CLOCK_WINDOW_SPAN_ERR) THEN
  ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC;;

let RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC =
  REWRITE_TAC[MATCH_MP RH_CLOCK_MATRIX_SRING (ASSUME `FINITE (c:C->bool)`)];;

let RH_CLOCK_WINDOW_SPAN_IN_SRING = prove
 (`!(r:R sring) (c:C->bool) x.
        FINITE c
        ==> (x IN sring_carrier (rh_clock_matrix_sring r c) <=>
             x IN rh_clock_matrix r c)`,
  SIMP_TAC[RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_WINDOW_SPAN_SUM_NEG = prove
 (`!(r:R sring) (c:C->bool) (s:A->bool) cf (g:A->C->C->R).
        FINITE c /\ FINITE s /\ (!e. g e IN rh_clock_matrix r c)
        ==> sring_sum (rh_clock_matrix_sring r c) s
              (\e. rh_clock_matrix_smul r c (sring_of_int r (--(cf e))) (g e)) =
            rh_clock_matrix_neg r c
              (sring_sum (rh_clock_matrix_sring r c) s
                 (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e)) (g e)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SMUL_NEG] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  ASM_SIMP_TAC[SRING_SUM_NEG; RH_CLOCK_WINDOW_SPAN_IN_SRING; RH_CLOCK_MATRIX_SMUL; SRING_OF_INT]);;

let RH_CLOCK_WINDOW_SPAN_SUM_ADD = prove
 (`!(r:R sring) (c:C->bool) (s:A->bool) cf cg (g:A->C->C->R).
        FINITE c /\ FINITE s /\ (!e. g e IN rh_clock_matrix r c)
        ==> sring_sum (rh_clock_matrix_sring r c) s
              (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e + cg e)) (g e)) =
            rh_clock_matrix_add r c
              (sring_sum (rh_clock_matrix_sring r c) s
                 (\e. rh_clock_matrix_smul r c (sring_of_int r (cf e)) (g e)))
              (sring_sum (rh_clock_matrix_sring r c) s
                 (\e. rh_clock_matrix_smul r c (sring_of_int r (cg e)) (g e)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SMUL_ADD] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  ASM_SIMP_TAC[SRING_SUM_ADD; RH_CLOCK_WINDOW_SPAN_IN_SRING; RH_CLOCK_MATRIX_SMUL; SRING_OF_INT]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_ERR = prove
 (`!(c:C->bool) t a b B m k terms n
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_window_problem c t a b B m k terms /\
        (!r TT gr.
           rh_clock_window_problem_test r c t a b m B TT gr
           ==> f r TT IN rh_clock_window_problem_err r c t a m k gr)
        ==> rh_clock_window_problem_good c t a b B m k terms n f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_window_problem_good] THEN
  EXISTS_TAC `\e:rh_clock_window_term. &0:int` THEN
  REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; LE_0] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST) THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_SPAN_ERR) THEN
  ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:R sring`; `TT:rh_clock_letter->C->C->R`;
                                `gr:num->num->(C->C->R)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:R sring->(rh_clock_letter->C->C->R)->C->C->R) r TT IN
                rh_clock_matrix r c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SMUL_0; RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN] THEN
  UNDISCH_TAC `(f:R sring->(rh_clock_letter->C->C->R)->C->C->R) r TT IN
               rh_clock_matrix r c` THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  ASM_SIMP_TAC[SRING_SUM_0; SRING_NEG_0; SRING_ADD_RZERO]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_TERM = prove
 (`!(c:C->bool) t a b B m k terms e
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_window_problem c t a b B m k terms /\
        rh_clock_window_term B e /\ rh_clock_window_term_bounds B m k e /\
        (!r TT gr.
           rh_clock_window_problem_test r c t a b m B TT gr
           ==> f r TT = rh_clock_window_term_eval r c t a b TT e)
        ==> rh_clock_window_problem_good c t a b B m k terms 0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_window_problem_good] THEN
  EXISTS_TAC `\e':rh_clock_window_term. if e' = e then &1:int else &0` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  RH_CLOCK_WINDOW_SPAN_GOOD_SETUP_TAC THEN
  SUBGOAL_THEN `(e:rh_clock_window_term) IN terms` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN; COND_RAND; COND_RATOR;
    RH_CLOCK_WINDOW_SPAN_SMUL_0; RH_CLOCK_WINDOW_SPAN_SMUL_1] THEN
  SUBGOAL_THEN
   `!e'. (if e' = e then rh_clock_window_term_eval r c t a b TT e'
          else rh_clock_matrix_zero r c) =
         (if e' = e then rh_clock_window_term_eval r c t a b TT e
          else rh_clock_matrix_zero (r:R sring) (c:C->bool))`
  (fun th -> REWRITE_TAC[]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN) THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  ASM_SIMP_TAC[SRING_SUM_DELTA; SRING_ADD_RNEG] THEN
  RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_MONO = prove
 (`!(c:C->bool) t a b B m k terms n n'
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_window_problem_good c t a b B m k terms n f /\ n <= n'
        ==> rh_clock_window_problem_good c t a b B m k terms n' f`,
  ASM_SMT_TAC[rh_clock_window_problem_good; LE_TRANS; LE_EXP]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR = prove
 (`!(c:C->bool) t a b B m k terms n
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R) g.
        rh_clock_window_problem_good c t a b B m k terms n f /\
        (!r TT gr.
           rh_clock_window_problem_test r c t a b m B TT gr
           ==> f r TT = g r TT)
        ==> rh_clock_window_problem_good c t a b B m k terms n g`,
  ASM_SMT_TAC[rh_clock_window_problem_good]);;

(* ------------------------------------------------------------------------- *)
(* Sums of matrices are matrices; two rearrangements of sums and negatives   *)
(* of matrices.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SPAN_SUM_IN = prove
 (`!(r:R sring) (c:C->bool) (s:A->bool) f.
        FINITE c
        ==> sring_sum (rh_clock_matrix_sring r c) s f IN rh_clock_matrix r c`,
  SIMP_TAC[GSYM RH_CLOCK_WINDOW_SPAN_IN_SRING; SRING_SUM]);;

let RH_CLOCK_WINDOW_SPAN_NEG_NEG = prove
 (`!(r:R sring) (c:C->bool) a x.
        FINITE c /\ a IN rh_clock_matrix r c /\ x IN rh_clock_matrix r c
        ==> rh_clock_matrix_add r c (rh_clock_matrix_neg r c a)
              (rh_clock_matrix_neg r c (rh_clock_matrix_neg r c x)) =
            rh_clock_matrix_neg r c
              (rh_clock_matrix_add r c a (rh_clock_matrix_neg r c x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN SIMP_TAC[SRING_NEG_ADD; SRING_NEG]);;

let RH_CLOCK_WINDOW_SPAN_ADD_NEG = prove
 (`!(r:R sring) (c:C->bool) a b x y.
        FINITE c /\ a IN rh_clock_matrix r c /\ b IN rh_clock_matrix r c /\
        x IN rh_clock_matrix r c /\ y IN rh_clock_matrix r c
        ==> rh_clock_matrix_add r c (rh_clock_matrix_add r c a b)
              (rh_clock_matrix_neg r c (rh_clock_matrix_add r c x y)) =
            rh_clock_matrix_add r c
              (rh_clock_matrix_add r c a (rh_clock_matrix_neg r c x))
              (rh_clock_matrix_add r c b (rh_clock_matrix_neg r c y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  SIMP_TAC[SRING_NEG_ADD; SRING_NEG; SRING_ADD_AC; SRING_ADD]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_NEG = prove
 (`!(c:C->bool) t a b B m k terms n
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_window_problem c t a b B m k terms /\
        rh_clock_window_problem_good c t a b B m k terms n f
        ==> rh_clock_window_problem_good c t a b B m k terms n
              (\r TT. rh_clock_matrix_neg r c (f r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_problem_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `cf:rh_clock_window_term->int` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\e:rh_clock_window_term. --(cf e):int` THEN
  ASM_REWRITE_TAC[INT_ABS_NEG] THEN
  RH_CLOCK_WINDOW_SPAN_GOOD_SETUP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SUM_NEG; RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN;
    RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_WINDOW_SPAN_NEG_NEG; RH_CLOCK_WINDOW_SPAN_SUM_IN]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_ADD = prove
 (`!(c:C->bool) t a b B m k terms n
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R) g.
        rh_clock_window_problem c t a b B m k terms /\
        rh_clock_window_problem_good c t a b B m k terms n f /\
        rh_clock_window_problem_good c t a b B m k terms n g
        ==> rh_clock_window_problem_good c t a b B m k terms (n + 1)
              (\r TT. rh_clock_matrix_add r c (f r TT) (g r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_problem_good] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `cf:rh_clock_window_term->int` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `cg:rh_clock_window_term->int` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\e:rh_clock_window_term. cf e + cg e:int` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[EXP_ADD];
    ALL_TAC] THEN
  RH_CLOCK_WINDOW_SPAN_GOOD_SETUP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SUM_ADD; RH_CLOCK_WINDOW_SPAN_TERM_EVAL_IN;
    RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_WINDOW_SPAN_ADD_NEG; RH_CLOCK_WINDOW_SPAN_SUM_IN]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB = prove
 (`!(c:C->bool) t a b B m k terms n
    (f:R sring->(rh_clock_letter->C->C->R)->C->C->R) g.
        rh_clock_window_problem c t a b B m k terms /\
        rh_clock_window_problem_good c t a b B m k terms n f /\
        rh_clock_window_problem_good c t a b B m k terms n g
        ==> rh_clock_window_problem_good c t a b B m k terms (n + 1)
              (\r TT. rh_clock_matrix_add r c (f r TT)
                        (rh_clock_matrix_neg r c (g r TT)))`,
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_PROBLEM_GOOD_ADD; RH_CLOCK_WINDOW_PROBLEM_GOOD_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Representability of the fast coefficients.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: window slots, the basic block expressions and their     *)
(* representation (RH_CLOCK_WINDOW_SPAN_BLOCK_BIT, _BLOCK_ASSIGNED, _ASSIGN, *)
(* _BLOCK_HIGH, _SPLIT_FAST).                                                *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_WINDOW_SPAN_COEFF_IN = prove
 (`!(r:R sring) (c:C->bool) t a b u (TT:A->C->C->R) s.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\ rh_clock_window_multiset s
        ==> rh_clock_window_series_coeff s (rh_clock_window_fast r c t u TT) IN
            rh_clock_matrix r c /\
            rh_clock_window_series_coeff s (rh_clock_window_window r c t a b TT) IN
            rh_clock_matrix r c`,
  ASM_SMT_TAC[RH_CLOCK_MATRIX_SRING; RH_CLOCK_WINDOW_NEWTON_COEFF_IN;
    RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA; rh_clock_window_window; SRING_MUL]);;

let RH_CLOCK_WINDOW_SPAN_TAIL_IN = prove
 (`!(c:C->bool) extra (r:R sring) TT.
        (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_problem_tail_bit c extra r TT IN rh_clock_matrix r c`,
  ASM_SMT_TAC[rh_clock_window_problem_tail_bit; RH_CLOCK_MATRIX_OPS_IN]);;

let rh_clock_window_span_block = new_definition
 `rh_clock_window_span_block (c:C->bool) (t:C->real) (a:real) (b:real)
      (s:rh_clock_letter->num) (j:num) (extra:bool) (r:R sring)
      (TT:rh_clock_letter->C->C->R) =
    rh_clock_matrix_mul r c
      (rh_clock_matrix_mul r c
         (rh_clock_window_series_coeff s (rh_clock_window_window r c t a b TT))
         (rh_clock_window_series_coeff
            (rh_clock_window_mset_replicate j rh_clock_letter_bit)
            (rh_clock_window_fast r c t b TT)))
      (rh_clock_window_problem_tail_bit c extra r TT)`;;

let RH_CLOCK_WINDOW_SPAN_BLOCK_IN = prove
 (`!(c:C->bool) t a b s j extra (r:R sring) TT.
        rh_clock_window_span_block c t a b s j extra r TT IN rh_clock_matrix r c`,
  REWRITE_TAC[rh_clock_window_span_block; RH_CLOCK_MATRIX_OPS_IN]);;

let RH_CLOCK_WINDOW_SPAN_BLOCK_BIT = prove
 (`!(c:C->bool) t a b (r:R sring) TT s j extra L P.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\
        (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
               rh_clock_matrix_mul r c (TT y) (TT x)) /\
        rh_clock_window_multiset s /\
        rh_clock_matrix_add r c (TT L) (rh_clock_matrix_neg r c (TT P)) =
        TT rh_clock_letter_bit
        ==> rh_clock_window_span_block c t a b
              (rh_clock_window_mset_cons rh_clock_letter_bit s) j extra r TT =
            rh_clock_matrix_add r c
              (rh_clock_window_span_block c t a b
                 (rh_clock_window_mset_cons L s) j extra r TT)
              (rh_clock_matrix_neg r c
                 (rh_clock_window_span_block c t a b
                    (rh_clock_window_mset_cons P s) j extra r TT))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                 `TT:rh_clock_letter->C->C->R`; `s:rh_clock_letter->num`]
    RH_CLOCK_WINDOW_WINDOW_MULTILINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `h:(C->C->R)->(C->C->R)` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `TT (L:rh_clock_letter) =
                rh_clock_matrix_add (r:R sring) (c:C->bool) (TT rh_clock_letter_bit)
                  (TT (P:rh_clock_letter))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ASSUME `!x. (TT:rh_clock_letter->C->C->R) x IN rh_clock_matrix r c`) THEN
    RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM SRING_ADD_ASSOC; SRING_NEG; SRING_ADD_LNEG; SRING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_window_span_block c t a b (rh_clock_window_mset_cons L s) j extra r TT =
    rh_clock_matrix_add (r:R sring) (c:C->bool)
      (rh_clock_window_span_block c t a b
         (rh_clock_window_mset_cons rh_clock_letter_bit s) j extra r TT)
      (rh_clock_window_span_block (c:C->bool) (t:C->real) (a:real) (b:real)
         (rh_clock_window_mset_cons P s) j extra r TT)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_clock_window_span_block] THEN
    SUBGOAL_THEN
     `(h:(C->C->R)->(C->C->R)) (TT rh_clock_letter_bit) IN rh_clock_matrix r c /\
      h (TT (P:rh_clock_letter)) IN rh_clock_matrix r c /\
      rh_clock_window_series_coeff
        (rh_clock_window_mset_replicate j rh_clock_letter_bit)
        (rh_clock_window_fast r c t b TT) IN rh_clock_matrix r c /\
      rh_clock_window_problem_tail_bit c extra (r:R sring)
        (TT:rh_clock_letter->C->C->R) IN rh_clock_matrix r c`
    MP_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_COEFF_IN; RH_CLOCK_WINDOW_SPAN_TAIL_IN;
                   RH_CLOCK_WINDOW_MULTISET_CLAUSES];
      ALL_TAC] THEN
    RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
    SIMP_TAC[SRING_ADD_RDISTRIB; SRING_MUL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:C->bool`; `t:C->real`; `a:real`; `b:real`;
    `rh_clock_window_mset_cons rh_clock_letter_bit (s:rh_clock_letter->num)`; `j:num`; `extra:bool`;
    `r:R sring`; `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_SPAN_BLOCK_IN) THEN
  MP_TAC(SPECL [`c:C->bool`; `t:C->real`; `a:real`; `b:real`;
    `rh_clock_window_mset_cons (P:rh_clock_letter) s`; `j:num`; `extra:bool`;
    `r:R sring`; `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_SPAN_BLOCK_IN) THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM SRING_ADD_ASSOC; SRING_NEG; SRING_ADD_RNEG; SRING_ADD_RZERO]);;

let rh_clock_window_span_slots = define
 `(rh_clock_window_span_slots (r:num) (l:num->num) (p:num->num)
      rh_clock_letter_bit = r) /\
  (rh_clock_window_span_slots r l p (rh_clock_letter_low i) = l i) /\
  (rh_clock_window_span_slots r l p (rh_clock_letter_pad i) = p i)`;;

let RH_CLOCK_WINDOW_SPAN_SLOTS_SUPP = prove
 (`!r l p.
        {x | ~(rh_clock_window_span_slots r l p x = 0)} =
        ({x | x = rh_clock_letter_bit /\ ~(r = 0)} UNION
         IMAGE rh_clock_letter_low {i | ~(l i = 0)}) UNION
        IMAGE rh_clock_letter_pad {i | ~(p i = 0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
  MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  ASM_SMT_TAC[rh_clock_window_span_slots]);;

let RH_CLOCK_WINDOW_SPAN_SLOTS_WSUM = prove
 (`!r l p (w:rh_clock_letter->num).
        rh_clock_window_multiset l /\ rh_clock_window_multiset p
        ==> nsum {x | ~(rh_clock_window_span_slots r l p x = 0)}
                 (\x. rh_clock_window_span_slots r l p x * w x) =
            r * w rh_clock_letter_bit +
            nsum {i | ~(l i = 0)} (\i. l i * w (rh_clock_letter_low i)) +
            nsum {i | ~(p i = 0)} (\i. p i * w (rh_clock_letter_pad i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset] THEN STRIP_TAC THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SPAN_SLOTS_SUPP] THEN
  SUBGOAL_THEN `FINITE {x | x = rh_clock_letter_bit /\ ~(r = 0)}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{rh_clock_letter_bit}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; DISJOINT; EXTENSION; IN_INTER; IN_UNION; IN_IMAGE;
      IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[RH_CLOCK_LETTER_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_UNION o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[NSUM_IMAGE; RH_CLOCK_LETTER_DISTINCT; o_DEF; rh_clock_window_span_slots;
    GSYM ADD_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `r = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; EMPTY_GSPEC; NSUM_CLAUSES;
                  SING_GSPEC; NSUM_SING]);;

let RH_CLOCK_WINDOW_SPAN_SLOTS_FACTS = prove
 (`!r l p.
        rh_clock_window_multiset l /\ rh_clock_window_multiset p
        ==> rh_clock_window_multiset (rh_clock_window_span_slots r l p) /\
            rh_clock_window_mset_card (rh_clock_window_span_slots r l p) =
            r + rh_clock_window_mset_card l + rh_clock_window_mset_card p /\
            nsum {x | ~(rh_clock_window_span_slots r l p x = 0)}
                 (\x. rh_clock_window_span_slots r l p x *
                      rh_clock_letter_scaled x) =
            rh_clock_window_mset_card l + rh_clock_window_mset_card p /\
            nsum {x | ~(rh_clock_window_span_slots r l p x = 0)}
                 (\x. rh_clock_window_span_slots r l p x *
                      rh_clock_letter_cost x) =
            rh_clock_window_mset_card l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_window_multiset; RH_CLOCK_WINDOW_SPAN_SLOTS_SUPP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[rh_clock_window_multiset]) THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{rh_clock_letter_bit}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
    MP_TAC(SPECL [`r:num`; `l:num->num`; `p:num->num`; `\x:rh_clock_letter. 1`]
      RH_CLOCK_WINDOW_SPAN_SLOTS_WSUM);
    MP_TAC(SPECL [`r:num`; `l:num->num`; `p:num->num`; `rh_clock_letter_scaled`]
      RH_CLOCK_WINDOW_SPAN_SLOTS_WSUM);
    MP_TAC(SPECL [`r:num`; `l:num->num`; `p:num->num`; `rh_clock_letter_cost`]
      RH_CLOCK_WINDOW_SPAN_SLOTS_WSUM)] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; rh_clock_window_mset_card; ETA_AX;
                  rh_clock_letter_scaled; rh_clock_letter_cost; NSUM_0;
                  ADD_CLAUSES]);;

let RH_CLOCK_WINDOW_SPAN_SLOTS_CONS = prove
 (`(!r l p. rh_clock_window_span_slots (r + 1) l p =
            rh_clock_window_mset_cons rh_clock_letter_bit
              (rh_clock_window_span_slots r l p)) /\
   (!r l p i. rh_clock_window_span_slots r (rh_clock_window_mset_cons i l) p =
              rh_clock_window_mset_cons (rh_clock_letter_low i)
                (rh_clock_window_span_slots r l p)) /\
   (!r l p i. rh_clock_window_span_slots r l (rh_clock_window_mset_cons i p) =
              rh_clock_window_mset_cons (rh_clock_letter_pad i)
                (rh_clock_window_span_slots r l p))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  ASM_SIMP_TAC[rh_clock_window_span_slots; rh_clock_window_mset_cons; RH_CLOCK_LETTER_DISTINCT]);;

let RH_CLOCK_WINDOW_SPAN_REPLICATE = prove
 (`!n (x:A). rh_clock_window_mset_card (rh_clock_window_mset_replicate n x) = n /\
            (!y. ~(rh_clock_window_mset_replicate n x y = 0) ==> y = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_mset_card;
    rh_clock_window_mset_replicate] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; NSUM_CLAUSES] THEN
  SUBGOAL_THEN `{y:A | ~((if y = x then n else 0) = 0)} = {x}` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[NSUM_SING]]);;

let RH_CLOCK_WINDOW_SPAN_BATCH = prove
 (`!B (m:num). rh_clock_window_multiset (\i. if i < B then 2 * m else 0) /\
         rh_clock_window_mset_card (\i. if i < B then 2 * m else 0) = 2 * m * B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_window_multiset; rh_clock_window_mset_card] THEN
  ASM_CASES_TAC `m = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; COND_ID; EMPTY_GSPEC; FINITE_EMPTY; NSUM_CLAUSES] THEN
  SUBGOAL_THEN `{i | ~((if i < B then 2 * m else 0) = 0)} = {i | i < (B:num)}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; NSUM_CONST; CARD_NUMSEG_LT] THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_SPAN_ERR_LEFT = prove
 (`!(r:R sring) (c:C->bool) t a m k gr x.
        FINITE c /\ rh_clock_pot r c gr /\ x IN gr (2 * k) m
        ==> x IN rh_clock_window_problem_err r c t a m k gr`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_window_problem_err; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`x:C->C->R`; `rh_clock_matrix_zero (r:R sring) (c:C->bool)`] THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_SPAN_SLOPE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_clock_pot]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:C->C->R) IN rh_clock_matrix r c` MP_TAC THENL
   [RH_CLOCK_WINDOW_SPAN_POT_TAC `2 * k` `m:num`; ALL_TAC] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN SIMP_TAC[SRING_ADD_RZERO]);;

let RH_CLOCK_WINDOW_SPAN_LETTERS = prove
 (`!B r0 l p.
        (!i. ~(l i = 0) ==> i < B) /\ (!i. ~(p i = 0) ==> i < B)
        ==> !x. ~(rh_clock_window_span_slots r0 l p x = 0)
                ==> x IN rh_clock_letters B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  REWRITE_TAC[rh_clock_window_span_slots; rh_clock_letters; IN_INSERT; IN_UNION;
              IN_ELIM_THM; RH_CLOCK_LETTER_DISTINCT] THEN
  ASM_MESON_TAC[]);;

let RH_CLOCK_WINDOW_SPAN_BLOCK_CORRECTION = prove
 (`!(c:C->bool) t a b B m k terms r0 j extra l p.
        rh_clock_window_problem c t a b B m k terms /\
        r0 + 2 * m * B + j + 1 <= 2 * k /\
        rh_clock_window_multiset l /\ rh_clock_window_multiset p /\
        (!i. ~(l i = 0) ==> i < B) /\ (!i. ~(p i = 0) ==> i < B) /\
        rh_clock_window_mset_card l + rh_clock_window_mset_card p = 2 * m * B /\
        m <= rh_clock_window_mset_card p
        ==> rh_clock_window_problem_good c t a b B m k terms 0
              (\(r:R sring) TT. rh_clock_window_span_block c t a b
                 (rh_clock_window_span_slots r0 l p) j extra r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_problem]) THEN
  SUBGOAL_THEN `?i. ~((p:num->num) i = 0)` STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `m <= rh_clock_window_mset_card (p:num->num)` THEN
    ASM_REWRITE_TAC[rh_clock_window_mset_card; EMPTY_GSPEC; NSUM_CLAUSES] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `p' = \x:num. if x = i then p x - 1 else p x` THEN
  SUBGOAL_THEN `rh_clock_window_mset_cons i p' = (p:num->num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_mset_cons; FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_multiset (p':num->num)` ASSUME_TAC THENL
   [MATCH_MP_TAC(last(CONJUNCTS RH_CLOCK_WINDOW_MULTISET_CLAUSES)) THEN
    EXISTS_TAC `p:num->num` THEN ASM_SMT_TAC[rh_clock_window_mset_le];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_mset_card (p':num->num) + 1 =
                rh_clock_window_mset_card (p:num->num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_TERM THEN
  EXISTS_TAC `rh_clock_window_term_mk (rh_clock_window_span_slots r0 l p') i j extra` THEN
  ASM_REWRITE_TAC[rh_clock_window_term; rh_clock_window_term_bounds;
                  rh_clock_window_term_slots; rh_clock_window_term_pad;
                  rh_clock_window_term_high] THEN
  MP_TAC(SPECL [`r0:num`; `l:num->num`; `p':num->num`] RH_CLOCK_WINDOW_SPAN_SLOTS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_LETTERS THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_problem_test]) THEN
  REWRITE_TAC[rh_clock_window_span_block; rh_clock_window_term_eval;
              rh_clock_window_term_slots; rh_clock_window_term_pad;
              rh_clock_window_term_high; rh_clock_window_term_extra;
              rh_clock_window_problem_tail_bit] THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `a:real`; `b:real`;
                 `TT:rh_clock_letter->C->C->R`; `rh_clock_letter_pad i`]
    RH_CLOCK_WINDOW_INSERT_WINDOW_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES_COEFF_D; RH_CLOCK_WINDOW_SPAN_SLOTS_CONS]);;

let RH_CLOCK_WINDOW_SPAN_FAST_GRADE = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT gr chunk lo mid hi pool u j.
        FINITE c /\ rh_clock_pot r c gr /\
        rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool /\
        (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_series_coeff
              (rh_clock_window_mset_replicate j rh_clock_letter_bit)
              (rh_clock_window_fast r c t u TT) IN gr j 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `rh_clock_letters B`;
                 `gr:num->num->(C->C->R)->bool`; `\s:rh_clock_letter->num. 0`;
                 `t:C->real`; `u:real`; `TT:rh_clock_letter->C->C->R`]
    RH_CLOCK_WINDOW_SCORED_FAST) THEN
  ASM_REWRITE_TAC[RH_CLOCK_WINDOW_SCORE_HOM_ZERO] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_TEST_SCORED; rh_clock_window_scored; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
    RH_CLOCK_WINDOW_SPAN_REPLICATE; rh_clock_window_path_grade; rh_clock_letters]);;

let RH_CLOCK_WINDOW_SPAN_BLOCK_CREDIT = prove
 (`!(c:C->bool) t a b B m k terms r0 j extra l p.
        rh_clock_window_problem c t a b B m k terms /\
        r0 + 2 * m * B + j + 1 <= 2 * k /\
        rh_clock_window_multiset l /\ rh_clock_window_multiset p /\
        (!i. ~(l i = 0) ==> i < B) /\ (!i. ~(p i = 0) ==> i < B) /\
        rh_clock_window_mset_card l + rh_clock_window_mset_card p = 2 * m * B /\
        (!i. i < B ==> m <= l i)
        ==> rh_clock_window_problem_good c t a b B m k terms 0
              (\(r:R sring) TT. rh_clock_window_span_block c t a b
                 (rh_clock_window_span_slots r0 l p) j extra r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_problem]) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_ERR THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_problem_test]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_pot]) THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_ERR_LEFT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`r0:num`; `l:num->num`; `p:num->num`] RH_CLOCK_WINDOW_SPAN_SLOTS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_clock_window_span_block] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET; IMP_IMP; RIGHT_IMP_FORALL_THM] (ASSUME
   `!d e h g. d <= e /\ g <= h
              ==> (gr:num->num->(C->C->R)->bool) d h SUBSET gr e g`)) THEN
  EXISTS_TAC `(rh_clock_window_mset_card
                 (rh_clock_window_span_slots r0 (l:num->num) p) + j) + 1` THEN
  EXISTS_TAC `(m + 0) + 0` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ASSUME `!d e h g x y. x IN (gr:num->num->(C->C->R)->bool) d h /\
      y IN gr e g ==> rh_clock_matrix_mul (r:R sring) (c:C->bool) x y IN
                      gr (d + e) (h + g)`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_WINDOW_FULL_CREDIT; rh_clock_window_span_slots;
      RH_CLOCK_WINDOW_SPAN_LETTERS; rh_clock_window_test; RH_CLOCK_WINDOW_SPAN_FAST_GRADE];
    REWRITE_TAC[rh_clock_window_problem_tail_bit] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[rh_clock_window_test; rh_clock_letters];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET; IMP_IMP; RIGHT_IMP_FORALL_THM] (ASSUME
       `!d e h g. d <= e /\ g <= h
                  ==> (gr:num->num->(C->C->R)->bool) d h SUBSET gr e g`)) THEN
      MAP_EVERY EXISTS_TAC [`0`; `0`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

let RH_CLOCK_WINDOW_SPAN_COUNT_LE_CARD = prove
 (`!(s:A->num) x. rh_clock_window_multiset s
                  ==> s x <= rh_clock_window_mset_card s`,
  ASM_SMT_TAC[rh_clock_window_mset_card; NSUM_SING; NSUM_SUBSET_SIMPLE;
    rh_clock_window_multiset]);;

let RH_CLOCK_WINDOW_SPAN_BLOCK_ASSIGNED = prove
 (`!(c:C->bool) t a b B m k terms r0 j extra l p.
        rh_clock_window_problem c t a b B m k terms /\
        r0 + 2 * m * B + j + 1 <= 2 * k /\
        (!i. l i + p i = (if i < B then 2 * m else 0))
        ==> rh_clock_window_problem_good c t a b B m k terms 0
              (\(r:R sring) TT. rh_clock_window_span_block c t a b
                 (rh_clock_window_span_slots r0 l p) j extra r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!i. ~((l:num->num) i = 0) ==> i < B) /\
                (!i. ~((p:num->num) i = 0) ==> i < B)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_multiset (l:num->num) /\
                rh_clock_window_multiset (p:num->num)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_clock_window_multiset] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < B}` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_mset_card (l:num->num) +
                rh_clock_window_mset_card (p:num->num) = 2 * m * B`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num->num`; `p:num->num`] RH_CLOCK_WINDOW_SLOPE_CARD_ADD_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RH_CLOCK_WINDOW_SPAN_BATCH];
    ALL_TAC] THEN
  ASM_CASES_TAC `m <= rh_clock_window_mset_card (p:num->num)` THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_BLOCK_CORRECTION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_BLOCK_CREDIT THEN
    ASM_SMT_TAC[RH_CLOCK_WINDOW_SPAN_COUNT_LE_CARD]]);;

let RH_CLOCK_WINDOW_SPAN_TEST_FACTS = prove
 (`!(r:R sring) (c:C->bool) t a b m B TT gr.
        rh_clock_window_problem_test r c t a b m B TT gr
        ==> rh_clock_pot r c gr /\ (!x. TT x IN rh_clock_matrix r c) /\
            (!x y. rh_clock_matrix_mul r c (TT x) (TT y) =
                   rh_clock_matrix_mul r c (TT y) (TT x)) /\
            (!j. j < B
                 ==> rh_clock_matrix_add r c (TT (rh_clock_letter_low j))
                       (rh_clock_matrix_neg r c (TT (rh_clock_letter_pad j))) =
                     TT rh_clock_letter_bit)`,
  ASM_SMT_TAC[rh_clock_window_problem_test; rh_clock_window_test]);;

let RH_CLOCK_WINDOW_SPAN_ASSIGN = prove
 (`!(c:C->bool) t a b B m k terms r0 j extra.
        rh_clock_window_problem c t a b B m k terms /\
        r0 + 2 * m * B + j + 1 <= 2 * k
        ==> !todo. rh_clock_window_multiset todo
                   ==> !l p. (!i. todo i + l i + p i =
                                  (if i < B then 2 * m else 0))
                             ==> rh_clock_window_problem_good c t a b B m k terms
                                   (rh_clock_window_mset_card todo)
                                   (\(r:R sring) TT. rh_clock_window_span_block c t a b
                                      (rh_clock_window_span_slots
                                         (r0 + rh_clock_window_mset_card todo) l p)
                                      j extra r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_MSET_INDUCT THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_CREDIT_CARD_EMPTY; ADD_CLAUSES; rh_clock_window_mset_empty;
      RH_CLOCK_WINDOW_SPAN_BLOCK_ASSIGNED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `todo:num->num`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SLOPE_CARD_CONS_LEMMA; ADD_ASSOC] THEN
  SUBGOAL_THEN `(i:num) < B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[rh_clock_window_mset_cons] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC
   `\(r:R sring) (TT:rh_clock_letter->C->C->R).
       rh_clock_matrix_add r (c:C->bool)
         ((\(r:R sring) TT. rh_clock_window_span_block c (t:C->real) a b
            (rh_clock_window_span_slots (r0 + rh_clock_window_mset_card (todo:num->num))
               (rh_clock_window_mset_cons i l) p) j extra r TT) r TT)
         (rh_clock_matrix_neg r c
           ((\(r:R sring) TT. rh_clock_window_span_block c t a b
             (rh_clock_window_span_slots (r0 + rh_clock_window_mset_card todo)
                l (rh_clock_window_mset_cons i p)) j extra r TT) r TT))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `x:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    REWRITE_TAC[rh_clock_window_mset_cons] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST_FACTS) THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_SPAN_SLOTS_CONS] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_BLOCK_BIT THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_clock_window_multiset (l:num->num) /\
                rh_clock_window_multiset (p:num->num)` MP_TAC THENL
   [REWRITE_TAC[rh_clock_window_multiset] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < B}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SLOTS_FACTS]]);;

let RH_CLOCK_WINDOW_SPAN_SLOTS_EMPTY = prove
 (`!n. rh_clock_window_span_slots n (\i. 0) (\i. 0) =
       rh_clock_window_mset_replicate n rh_clock_letter_bit`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC rh_clock_letter_INDUCT THEN
  REWRITE_TAC[rh_clock_window_span_slots; rh_clock_window_mset_replicate;
              RH_CLOCK_LETTER_DISTINCT]);;

let RH_CLOCK_WINDOW_SPAN_FAST_HIGH = prove
 (`!(r:R sring) (c:C->bool) t b TT n.
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c) /\ &0 <= b /\
        (!i j. i IN c /\ j IN c ==> t i - t j < &n * b)
        ==> rh_clock_window_series_coeff
              (rh_clock_window_mset_replicate n rh_clock_letter_bit)
              (rh_clock_window_fast r c t b TT) = rh_clock_matrix_zero r c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`; `t:C->real`; `b:real`;
                 `TT:rh_clock_letter->C->C->R`] RH_CLOCK_WINDOW_ON_SIDE_FAST) THEN
  ASM_REWRITE_TAC[rh_clock_window_on_side; rh_clock_window_series_graded] THEN
  DISCH_THEN(MP_TAC o SPEC `rh_clock_window_mset_replicate n rh_clock_letter_bit`) THEN
  REWRITE_TAC[RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SPAN_REPLICATE;
              ADD_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R sring`; `c:C->bool`;
    `rh_clock_window_series_coeff (rh_clock_window_mset_replicate n rh_clock_letter_bit)
       (rh_clock_window_fast r c t b (TT:rh_clock_letter->C->C->R))`;
    `rh_clock_matrix_zero (r:R sring) (c:C->bool)`] RH_CLOCK_MATRIX_EQ) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_COEFF_IN; RH_CLOCK_WINDOW_MULTISET_CLAUSES;
               RH_CLOCK_MATRIX_OPS_IN] THEN
  DISCH_THEN(K ALL_TAC) THEN MAP_EVERY X_GEN_TAC [`u:C`; `v:C`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
  ASM_SMT_TAC[RH_CLOCK_WINDOW_ALLOWS_OF_MEM_SLOPE; rh_clock_window_side_allows]);;

let RH_CLOCK_WINDOW_SPAN_BLOCK_HIGH = prove
 (`!(c:C->bool) t a b B m k terms i j extra.
        rh_clock_window_problem c t a b B m k terms /\
        k <= i + j /\ i + j + 1 <= 2 * k
        ==> rh_clock_window_problem_good c t a b B m k terms (2 * m * B)
              (\(r:R sring) TT. rh_clock_window_span_block c t a b
                 (rh_clock_window_mset_replicate i rh_clock_letter_bit) j extra r TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_window_problem]) THEN
  ASM_CASES_TAC `2 * m * B <= i` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `r0:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    MP_TAC(SPEC_ALL RH_CLOCK_WINDOW_SPAN_ASSIGN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `\i:num. if i < B then 2 * m else 0`) THEN
    REWRITE_TAC[RH_CLOCK_WINDOW_SPAN_BATCH] THEN
    DISCH_THEN(MP_TAC o SPECL [`\i:num. 0`; `\i:num. 0`]) THEN
    REWRITE_TAC[ADD_CLAUSES; RH_CLOCK_WINDOW_SPAN_SLOTS_EMPTY; ADD_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_OF_ERR THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST_FACTS) THEN
  SUBGOAL_THEN
   `rh_clock_window_series_coeff
      (rh_clock_window_mset_replicate j rh_clock_letter_bit)
      (rh_clock_window_fast r c t b (TT:rh_clock_letter->C->C->R)) =
    rh_clock_matrix_zero r c` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_FAST_HIGH THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:C`; `v:C`] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LTE_TRANS `&(2 * m * B) * b` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_clock_window_span_block] THEN
  SUBGOAL_THEN
   `rh_clock_window_series_coeff
      (rh_clock_window_mset_replicate i rh_clock_letter_bit)
      (rh_clock_window_window r c t a b (TT:rh_clock_letter->C->C->R)) IN
    rh_clock_matrix r c /\
    rh_clock_window_problem_tail_bit c extra r TT IN rh_clock_matrix r c`
  MP_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_COEFF_IN; RH_CLOCK_WINDOW_SPAN_TAIL_IN;
                 RH_CLOCK_WINDOW_MULTISET_CLAUSES];
    ALL_TAC] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN
  SIMP_TAC[SRING_MUL_RZERO; SRING_MUL_LZERO] THEN
  DISCH_TAC THEN RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC THEN ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_ERR]);;

let RH_CLOCK_WINDOW_SPAN_ITER_D_IN = prove
 (`!(r:R sring) (x:A) i f.
        f IN rh_clock_window_series_carrier r
        ==> ITER i (rh_clock_window_series_d x) f IN
            rh_clock_window_series_carrier r`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ITER; RH_CLOCK_WINDOW_SERIES_CLOSED]);;

let RH_CLOCK_WINDOW_SPAN_SERIES_IN = prove
 (`!(r:R sring) (c:C->bool) t a b u (TT:A->C->C->R).
        FINITE c /\ (!x. TT x IN rh_clock_matrix r c)
        ==> rh_clock_window_fast r c t u TT IN
            rh_clock_window_series_carrier (rh_clock_matrix_sring r c) /\
            rh_clock_window_window r c t a b TT IN
            rh_clock_window_series_carrier (rh_clock_matrix_sring r c)`,
  ASM_SMT_TAC[RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SLOPE_FACTOR_CARRIER_LEMMA;
    rh_clock_window_window; SRING_MUL]);;

let RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES = prove
 (`(!x:A. rh_clock_window_mset_replicate 0 x = rh_clock_window_mset_empty) /\
   (!n x:A. rh_clock_window_mset_replicate (SUC n) x =
            rh_clock_window_mset_cons x (rh_clock_window_mset_replicate n x))`,
  REWRITE_TAC[rh_clock_window_mset_replicate; rh_clock_window_mset_empty;
              rh_clock_window_mset_cons; FUN_EQ_THM; COND_ID] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let RH_CLOCK_WINDOW_SPAN_SPLIT_FAST = prove
 (`!(c:C->bool) t a b B m k terms extra n.
        rh_clock_window_problem c t a b B m k terms
        ==> !i j. k <= i + j + n /\ i + j + n < 2 * k
                  ==> rh_clock_window_problem_good c t a b B m k terms
                        (2 * m * B + n)
                        (\(r:R sring) TT. rh_clock_matrix_mul r c
                           (rh_clock_window_series_coeff
                              (rh_clock_window_mset_replicate n rh_clock_letter_bit)
                              (sring_mul
                                 (rh_clock_window_series (rh_clock_matrix_sring r c))
                                 (ITER i (rh_clock_window_series_d rh_clock_letter_bit)
                                    (rh_clock_window_window r c t a b TT))
                                 (ITER j (rh_clock_window_series_d rh_clock_letter_bit)
                                    (rh_clock_window_fast r c t b TT))))
                           (rh_clock_window_problem_tail_bit c extra r TT))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
    EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
       rh_clock_window_span_block c t a b
         (rh_clock_window_mset_replicate i rh_clock_letter_bit) j extra r TT` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_CLOCK_WINDOW_SPAN_BLOCK_HIGH THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST_FACTS) THEN
    ASM_SIMP_TAC[rh_clock_window_span_block; RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES;
      RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_COEFF_MUL_EMPTY;
      RH_CLOCK_WINDOW_SPAN_ITER_D_IN; RH_CLOCK_WINDOW_SPAN_SERIES_IN;
      RH_CLOCK_WINDOW_SERIES_COEFF_EMPTY_ITERATE_D] THEN
    RH_CLOCK_WINDOW_SPAN_FROM_SRING_TAC;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
     rh_clock_matrix_add r c
      ((\(r:R sring) TT. rh_clock_matrix_mul r c
         (rh_clock_window_series_coeff
            (rh_clock_window_mset_replicate n rh_clock_letter_bit)
            (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
               (ITER (i + 1) (rh_clock_window_series_d rh_clock_letter_bit)
                  (rh_clock_window_window r c t a b TT))
               (ITER j (rh_clock_window_series_d rh_clock_letter_bit)
                  (rh_clock_window_fast r c t b TT))))
         (rh_clock_window_problem_tail_bit c extra r TT)) r TT)
      ((\(r:R sring) TT. rh_clock_matrix_mul r c
         (rh_clock_window_series_coeff
            (rh_clock_window_mset_replicate n rh_clock_letter_bit)
            (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
               (ITER i (rh_clock_window_series_d rh_clock_letter_bit)
                  (rh_clock_window_window r c t a b TT))
               (ITER (j + 1) (rh_clock_window_series_d rh_clock_letter_bit)
                  (rh_clock_window_fast r c t b TT))))
         (rh_clock_window_problem_tail_bit c extra r TT)) r TT)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 * m * B + SUC n = (2 * m * B + n) + 1`] THEN
    MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_CLOCK_WINDOW_SPAN_TEST_FACTS) THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_REPLICATE_CLAUSES; GSYM RH_CLOCK_WINDOW_SERIES_COEFF_D;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SERIES; RH_CLOCK_WINDOW_SERIES_D_MUL;
    RH_CLOCK_WINDOW_SPAN_ITER_D_IN; RH_CLOCK_WINDOW_SPAN_SERIES_IN;
    RH_CLOCK_WINDOW_SERIES_COEFF_ADD; GSYM ADD1; ITER] THEN
  RH_CLOCK_WINDOW_SPAN_TO_SRING_TAC THEN ASM_SMT_TAC[SRING_ADD_RDISTRIB;
    RH_CLOCK_WINDOW_SPAN_IN_SRING; RH_CLOCK_WINDOW_SPAN_TAIL_IN; RH_CLOCK_WINDOW_SERIES_COEFF_IN;
    RH_CLOCK_WINDOW_MULTISET_CLAUSES; RH_CLOCK_WINDOW_SERIES_OPS_IN]);;

let RH_CLOCK_WINDOW_PROBLEM_GOOD_FAST = prove
 (`!(c:C->bool) t a b B m k terms extra n.
        rh_clock_window_problem c t a b B m k terms /\ k <= n /\ n < 2 * k
        ==> rh_clock_window_problem_good c t a b B m k terms (3 * k)
              (\(r:R sring) TT.
                  rh_clock_matrix_mul r c
                    (rh_clock_window_series_coeff
                       (rh_clock_window_mset_replicate n rh_clock_letter_bit)
                       (rh_clock_window_fast r c t a TT))
                    (rh_clock_window_problem_tail_bit c extra r TT))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_window_problem]; ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_MONO THEN
  EXISTS_TAC `2 * m * B + n` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_WINDOW_PROBLEM_K_EQ) THEN
    ASM_ARITH_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_WINDOW_PROBLEM_GOOD_CONGR THEN
  EXISTS_TAC `\(r:R sring) (TT:rh_clock_letter->C->C->R).
     rh_clock_matrix_mul r c
      (rh_clock_window_series_coeff
         (rh_clock_window_mset_replicate n rh_clock_letter_bit)
         (sring_mul (rh_clock_window_series (rh_clock_matrix_sring r c))
            (ITER 0 (rh_clock_window_series_d rh_clock_letter_bit)
               (rh_clock_window_window r c t a b TT))
            (ITER 0 (rh_clock_window_series_d rh_clock_letter_bit)
               (rh_clock_window_fast r c t b TT))))
      (rh_clock_window_problem_tail_bit c extra r TT)` THEN
  ASM_SIMP_TAC[RH_CLOCK_WINDOW_SPAN_SPLIT_FAST; ADD_CLAUSES; RH_CLOCK_WINDOW_SPAN_TEST_FACTS; ITER;
    RH_CLOCK_WINDOW_WINDOW_MUL_FAST]);;
