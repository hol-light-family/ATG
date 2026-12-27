(* ========================================================================= *)
(* Representability calculus for the correction formula: setups, charges     *)
(* that add under products, certificates and the predicate                   *)
(* rh_clock_formula_rep p c t n ch x (x is computed by a formula within      *)
(* the budget of n rounds), with the rules RH_CLOCK_FORMULA_REP_...:         *)
(* weakening, more rounds, zero, sums, products, diagonals, one, negation,   *)
(* integer multiples, masks, letters and masked pads.                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A setup is the data p:rh_clock_params, c:C->bool, t:C->real with the   *)
(*    predicate rh_clock_formula_setup p c t (rh_clock_params p, FINITE c,   *)
(*    a bound for the number of cells and a bound for the differences of     *)
(*    the times t, for cells in c). The base of the bounds is                *)
(*    rh_clock_formula_setup_base p c.                                       *)
(*  - An input is a pair r:R sring, TT with rh_clock_formula_input p c r TT  *)
(*    (TT l a matrix over c for the letters of the alphabet). What is        *)
(*    represented (a matrix for every input) is a function                   *)
(*    x:R sring->(rh_clock_letter->C->C->R)->C->C->R; the ring type R is a   *)
(*    type variable (fixed in each use), as in RH/rh_clock_formula_api.ml.   *)
(*    The operations on these functions (zero, one, sum, product,            *)
(*    negation, integer and natural multiples, masks) are the pointwise      *)
(*    matrix operations of RH/rh_clock_formula_expr.ml and                   *)
(*    RH/rh_clock_window_api.ml, written as lambda terms in the rules; the   *)
(*    finite sum is sring_sum in rh_clock_matrix_sring r c, an integer z     *)
(*    times x is rh_clock_matrix_smul r c (sring_of_int r z) x.              *)
(*  - A charge (three naturals and a truth value) is the record type         *)
(*    rh_clock_formula_charge with constructor rh_clock_formula_charge_mk    *)
(*    and accessors rh_clock_formula_charge_deg, _low, _scaled, _force;      *)
(*    zero and sum are rh_clock_formula_charge_zero and                      *)
(*    rh_clock_formula_charge_add, a commutative monoid                      *)
(*    (RH_CLOCK_FORMULA_CHARGE_ADD_MONOID). (The constant                    *)
(*    rh_clock_formula_charge of RH/rh_clock_formula_packed.ml has the       *)
(*    same name as this type; type and constant names do not clash.)         *)
(*  - The certification predicate for blocks is rh_clock_formula_mark p t,   *)
(*    a certificate with capacity v is rh_clock_formula_cert p c t v ch x f  *)
(*    and representability in n rounds is rh_clock_formula_rep p c t n ch x. *)
(*  - A certificate records rh_clock_formula_over c (letters) f (f is a      *)
(*    formula over the cells and the alphabet, see                           *)
(*    RH/rh_clock_formula_api.ml), and its equation is for the inputs of     *)
(*    rh_clock_formula_input.                                                *)
(*  - The rules assume rh_clock_formula_setup p c t, except                  *)
(*    RH_CLOCK_FORMULA_REP_WEAKEN and RH_CLOCK_FORMULA_REP_MONO;             *)
(*    RH_CLOCK_FORMULA_REP_LETTER and RH_CLOCK_FORMULA_REP_MASKED_PAD        *)
(*    assume the letter in the alphabet; RH_CLOCK_FORMULA_REP_SUM is over    *)
(*    a finite set s of any type.                                            *)
(*                                                                           *)
(* Priority: prioritize_num (budgets); reals and ring elements are typed.    *)
(* ========================================================================= *)
(* Pruned for this repository: 65 of the 66 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_clock_formula_expr.ml";;
needs "RH/rh_clock_params.ml";;
needs "RH/rh_clock_window_api.ml";;
needs "RH/rh_clock_formula_api.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Setups and the base of the quasi-polynomial bounds.                       *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_setup = new_definition
 `rh_clock_formula_setup (p:rh_clock_params) (c:C->bool) (t:C->real) <=>
        rh_clock_params p /\ FINITE c /\
        &(CARD c) <= exp(&(rh_clock_params_big_b p) pow 4) /\
        (!i j. i IN c /\ j IN c
               ==> t i - t j <= &4 / &(rh_clock_params_q p))`;;

let rh_clock_formula_setup_base = new_definition
 `rh_clock_formula_setup_base (p:rh_clock_params) (c:C->bool) =
        MAX (MAX 100 (CARD c EXP 2))
            ((2 * rh_clock_params_k p + 1) EXP
             (2 * rh_clock_params_big_b p + 4))`;;

let RH_CLOCK_FORMULA_SETUP_BASE_GE = prove
 (`!p (c:C->bool). 100 <= rh_clock_formula_setup_base p c`,
  REWRITE_TAC[rh_clock_formula_setup_base] THEN ARITH_TAC);;

let RH_CLOCK_FORMULA_SETUP_BLOCKS_LE_BASE = prove
 (`!p (c:C->bool). CARD c EXP 2 <= rh_clock_formula_setup_base p c`,
  REWRITE_TAC[rh_clock_formula_setup_base] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Inputs (letter matrices) and the certification predicate for blocks.      *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_input = new_definition
 `rh_clock_formula_input (p:rh_clock_params) (c:C->bool) (r:R sring)
                         (TT:rh_clock_letter->C->C->R) <=>
        !l. l IN rh_clock_letters (rh_clock_params_big_b p)
            ==> TT l IN rh_clock_matrix r c`;;

let rh_clock_formula_mark = new_definition
 `rh_clock_formula_mark (p:rh_clock_params) (t:C->real) (i:C) (j:C)
                        (l:rh_clock_letter) <=>
        rh_clock_letter_is_pad l /\ rh_clock_params_a p <= t i - t j`;;

(* ------------------------------------------------------------------------- *)
(* Charges.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_charge_INDUCT,rh_clock_formula_charge_RECURSION =
  define_type
   "rh_clock_formula_charge = rh_clock_formula_charge_mk num num num bool";;

let rh_clock_formula_charge_deg = define
 `rh_clock_formula_charge_deg (rh_clock_formula_charge_mk d l s b) = d`;;

let rh_clock_formula_charge_low = define
 `rh_clock_formula_charge_low (rh_clock_formula_charge_mk d l s b) = l`;;

let rh_clock_formula_charge_scaled = define
 `rh_clock_formula_charge_scaled (rh_clock_formula_charge_mk d l s b) = s`;;

let rh_clock_formula_charge_force = define
 `rh_clock_formula_charge_force (rh_clock_formula_charge_mk d l s b) = b`;;

let rh_clock_formula_charge_zero = new_definition
 `rh_clock_formula_charge_zero = rh_clock_formula_charge_mk 0 0 0 F`;;

let rh_clock_formula_charge_add = new_definition
 `rh_clock_formula_charge_add x y =
        rh_clock_formula_charge_mk
          (rh_clock_formula_charge_deg x + rh_clock_formula_charge_deg y)
          (rh_clock_formula_charge_low x + rh_clock_formula_charge_low y)
          (rh_clock_formula_charge_scaled x +
           rh_clock_formula_charge_scaled y)
          (rh_clock_formula_charge_force x \/
           rh_clock_formula_charge_force y)`;;

let RH_CLOCK_FORMULA_CHARGE_CASES = prove_cases_thm rh_clock_formula_charge_INDUCT;;

let RH_CLOCK_FORMULA_CHARGE_EXT = prove
 (`!x y. x = y <=>
         rh_clock_formula_charge_deg x = rh_clock_formula_charge_deg y /\
         rh_clock_formula_charge_low x = rh_clock_formula_charge_low y /\
         rh_clock_formula_charge_scaled x =
         rh_clock_formula_charge_scaled y /\
         (rh_clock_formula_charge_force x <=>
          rh_clock_formula_charge_force y)`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_CHARGE_CASES; rh_clock_formula_charge_deg;
    rh_clock_formula_charge_low; rh_clock_formula_charge_scaled;
    rh_clock_formula_charge_force]);;

let RH_CLOCK_FORMULA_CHARGE_ZERO = prove
 (`rh_clock_formula_charge_deg rh_clock_formula_charge_zero = 0 /\
   rh_clock_formula_charge_low rh_clock_formula_charge_zero = 0 /\
   rh_clock_formula_charge_scaled rh_clock_formula_charge_zero = 0 /\
   ~rh_clock_formula_charge_force rh_clock_formula_charge_zero`,
  REWRITE_TAC[rh_clock_formula_charge_zero; rh_clock_formula_charge_deg;
              rh_clock_formula_charge_low; rh_clock_formula_charge_scaled;
              rh_clock_formula_charge_force]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_DEG = prove
 (`!x y. rh_clock_formula_charge_deg (rh_clock_formula_charge_add x y) =
         rh_clock_formula_charge_deg x + rh_clock_formula_charge_deg y`,
  REWRITE_TAC[rh_clock_formula_charge_add; rh_clock_formula_charge_deg]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_LOW = prove
 (`!x y. rh_clock_formula_charge_low (rh_clock_formula_charge_add x y) =
         rh_clock_formula_charge_low x + rh_clock_formula_charge_low y`,
  REWRITE_TAC[rh_clock_formula_charge_add; rh_clock_formula_charge_low]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_SCALED = prove
 (`!x y. rh_clock_formula_charge_scaled (rh_clock_formula_charge_add x y) =
         rh_clock_formula_charge_scaled x + rh_clock_formula_charge_scaled y`,
  REWRITE_TAC[rh_clock_formula_charge_add; rh_clock_formula_charge_scaled]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_FORCE = prove
 (`!x y. rh_clock_formula_charge_force (rh_clock_formula_charge_add x y) <=>
         rh_clock_formula_charge_force x \/ rh_clock_formula_charge_force y`,
  REWRITE_TAC[rh_clock_formula_charge_add; rh_clock_formula_charge_force]);;

let RH_CLOCK_FORMULA_CHARGE_ADD_MONOID = prove
 (`(!x. rh_clock_formula_charge_add rh_clock_formula_charge_zero x = x) /\
   (!x. rh_clock_formula_charge_add x rh_clock_formula_charge_zero = x) /\
   (!x y z. rh_clock_formula_charge_add x (rh_clock_formula_charge_add y z) =
            rh_clock_formula_charge_add (rh_clock_formula_charge_add x y) z) /\
   (!x y. rh_clock_formula_charge_add x y = rh_clock_formula_charge_add y x)`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_CHARGE_EXT; RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
    RH_CLOCK_FORMULA_CHARGE_ADD_LOW; RH_CLOCK_FORMULA_CHARGE_ADD_SCALED;
    RH_CLOCK_FORMULA_CHARGE_ADD_FORCE; RH_CLOCK_FORMULA_CHARGE_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Certificates (with capacity v) and representability in n rounds.          *)
(* ------------------------------------------------------------------------- *)

let rh_clock_formula_cert = new_definition
 `rh_clock_formula_cert (p:rh_clock_params) (c:C->bool) (t:C->real) (v:num)
     (ch:rh_clock_formula_charge)
     (x:R sring->(rh_clock_letter->C->C->R)->C->C->R)
     (f:(C,rh_clock_letter)rh_clock_expr) <=>
        rh_clock_formula_over c (rh_clock_letters (rh_clock_params_big_b p)) f /\
        rh_clock_expr_deg (\l. 1) f <= rh_clock_formula_charge_deg ch /\
        rh_clock_expr_deg rh_clock_letter_cost f <=
        rh_clock_formula_charge_low ch /\
        rh_clock_expr_homogeneous rh_clock_letter_scaled f
                                  (rh_clock_formula_charge_scaled ch) /\
        (rh_clock_formula_charge_force ch
         ==> rh_clock_expr_forces (rh_clock_formula_mark p t) f) /\
        rh_clock_expr_leaves f <= v * rh_clock_formula_charge_deg ch /\
        rh_clock_expr_mass f <= v EXP rh_clock_formula_charge_deg ch /\
        (!r TT. rh_clock_formula_input p c r TT
                ==> rh_clock_expr_eval r c TT f = x r TT)`;;

let rh_clock_formula_rep = new_definition
 `rh_clock_formula_rep (p:rh_clock_params) (c:C->bool) (t:C->real) (n:num)
     (ch:rh_clock_formula_charge)
     (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) <=>
        ?f. rh_clock_formula_cert p c t (rh_clock_formula_setup_base p c EXP n)
                                  ch x f`;;

(* ------------------------------------------------------------------------- *)
(* The rules of the calculus.                                                *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_FORMULA_M_APPLY = prove
 (`!(r:R sring) (c:C->bool) i j.
        i IN c /\ j IN c
        ==> (!M. rh_clock_matrix_neg r c M i j = sring_neg r (M i j)) /\
            (!M N. rh_clock_matrix_add r c M N i j =
                   sring_add r (M i j) (N i j)) /\
            (!M N. rh_clock_matrix_mul r c M N i j =
                   sring_sum r c (\l. sring_mul r (M i l) (N l j))) /\
            rh_clock_matrix_zero r c i j = sring_0 r /\
            rh_clock_matrix_one r c i j =
            (if i = j then sring_1 r else sring_0 r) /\
            (!d. rh_clock_matrix_diagonal r c d i j =
                 (if i = j then d i else sring_0 r)) /\
            (!i0 j0 x. rh_clock_matrix_single r c i0 j0 x i j =
                       (if i = i0 /\ j = j0 then x else sring_0 r)) /\
            (!a M. rh_clock_matrix_smul r c a M i j = sring_mul r a (M i j))`,
  SIMP_TAC[rh_clock_matrix_neg; rh_clock_matrix_add; rh_clock_matrix_mul;
           rh_clock_matrix_zero; rh_clock_matrix_one; rh_clock_matrix_diagonal;
           rh_clock_matrix_single; rh_clock_matrix_smul; RESTRICTION]);;

let RH_CLOCK_FORMULA_M_ENTRY = prove
 (`!(r:R sring) (c:C->bool) M i j.
        M IN rh_clock_matrix r c /\ i IN c /\ j IN c
        ==> M i j IN sring_carrier r`,
  SIMP_TAC[RH_CLOCK_MATRIX_IN]);;

let RH_CLOCK_FORMULA_M_SRING = prove
 (`!(r:R sring) (c:C->bool) M N.
        FINITE c /\ M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c
        ==> rh_clock_matrix_add r c M N IN rh_clock_matrix r c /\
            rh_clock_matrix_mul r c M N IN rh_clock_matrix r c /\
            rh_clock_matrix_neg r c M IN rh_clock_matrix r c /\
            rh_clock_matrix_zero r c IN rh_clock_matrix r c /\
            rh_clock_matrix_one r c IN rh_clock_matrix r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_MATRIX_SRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(M:C->C->R) IN rh_clock_matrix r c` THEN
  UNDISCH_TAC `(N:C->C->R) IN rh_clock_matrix r c` THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  SIMP_TAC[SRING_ADD; SRING_MUL; SRING_NEG; SRING_0; SRING_1]);;

let RH_CLOCK_FORMULA_M_EVAL = prove
 (`!(r:R sring) (c:C->bool) (ls:L->bool) TT.
        FINITE c /\ (!l. l IN ls ==> TT l IN rh_clock_matrix r c)
        ==> !f. rh_clock_formula_over c ls f
                ==> rh_clock_expr_eval r c TT f IN rh_clock_matrix r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC rh_clock_expr_INDUCT THEN
  ASM_SMT_TAC[rh_clock_formula_over; rh_clock_expr_eval; RH_CLOCK_MATRIX_DIAGONAL;
    SRING_OF_INT; SRING_0; RH_CLOCK_MATRIX_SINGLE; RH_CLOCK_FORMULA_M_ENTRY;
    RH_CLOCK_FORMULA_M_SRING]);;

let RH_CLOCK_FORMULA_M_DIAG_MUL = prove
 (`!(r:R sring) (c:C->bool) d M i j.
        FINITE c /\ M IN rh_clock_matrix r c /\
        (!k. k IN c ==> d k IN sring_carrier r) /\ i IN c /\ j IN c
        ==> rh_clock_matrix_mul r c (rh_clock_matrix_diagonal r c d) M i j =
            sring_mul r (d i) (M i j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `sring_sum r c (\l:C. if l = i then sring_mul r (d i) ((M:C->C->R) i j)
                         else sring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_APPLY] THEN
    ASM_SMT_TAC[SRING_MUL_LZERO; RH_CLOCK_FORMULA_M_ENTRY];
    ASM_SIMP_TAC[SRING_SUM_DELTA; SRING_MUL; RH_CLOCK_FORMULA_M_ENTRY]]);;

let RH_CLOCK_FORMULA_M_MUL_DIAG = prove
 (`!(r:R sring) (c:C->bool) d M i j.
        FINITE c /\ M IN rh_clock_matrix r c /\
        (!k. k IN c ==> d k IN sring_carrier r) /\ i IN c /\ j IN c
        ==> rh_clock_matrix_mul r c M (rh_clock_matrix_diagonal r c d) i j =
            sring_mul r (M i j) (d j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `sring_sum r c (\l:C. if l = j then sring_mul r ((M:C->C->R) i j) (d j)
                         else sring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_APPLY] THEN
    ASM_SMT_TAC[SRING_MUL_RZERO; RH_CLOCK_FORMULA_M_ENTRY];
    ASM_SIMP_TAC[SRING_SUM_DELTA; SRING_MUL; RH_CLOCK_FORMULA_M_ENTRY]]);;

let RH_CLOCK_FORMULA_M_SUM_ENTRY = prove
 (`!(r:R sring) (c:C->bool) (A:K->C->C->R) i j.
        FINITE c /\ i IN c /\ j IN c
        ==> !s. FINITE s /\ (!k. k IN s ==> A k IN rh_clock_matrix r c)
                ==> sring_sum (rh_clock_matrix_sring r c) s A i j =
                    sring_sum r s (\k. A k i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[SRING_SUM_CLAUSES; RH_CLOCK_FORMULA_M_APPLY; FORALL_IN_INSERT;
    RH_CLOCK_FORMULA_M_ENTRY; RH_CLOCK_MATRIX_SRING]);;

let RH_CLOCK_FORMULA_M_SINGLE_DIAG = prove
 (`!(r:R sring) (c:C->bool) i.
        rh_clock_matrix_single r c i i (sring_1 r) =
        rh_clock_matrix_diagonal r c (\k. if k = i then sring_1 r else sring_0 r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_matrix_single; rh_clock_matrix_diagonal] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MESON_TAC[]);;

let RH_CLOCK_FORMULA_M_DECOMP = prove
 (`!(r:R sring) (c:C->bool) P M.
        FINITE c /\ M IN rh_clock_matrix r c
        ==> sring_sum (rh_clock_matrix_sring r c) (c CROSS c)
              (\ij. if P (FST ij) (SND ij)
                    then rh_clock_matrix_single r c (FST ij) (SND ij)
                           (M (FST ij) (SND ij))
                    else rh_clock_matrix_zero r c) =
            rh_clock_mask r c P M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_MATRIX_SRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ij. ij IN c CROSS c
         ==> (if P (FST ij) (SND ij)
              then rh_clock_matrix_single r c (FST ij) (SND ij)
                     ((M:C->C->R) (FST ij) (SND ij))
              else rh_clock_matrix_zero r c) IN rh_clock_matrix r c`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_SRING] THEN
    ASM_SMT_TAC[RH_CLOCK_MATRIX_SINGLE; RH_CLOCK_FORMULA_M_ENTRY];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`]
               RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SRING_SUM];
    MATCH_MP_TAC RH_CLOCK_MASK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_SUM_ENTRY; FINITE_CROSS; RH_CLOCK_MASK_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `sring_sum r (c CROSS c)
      (\ij:C#C. if ij = (a,b) then (if (P:C->C->bool) a b then (M:C->C->R) a b
                                    else sring_0 r)
                else sring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SRING_SUM_EQ THEN ASM_SMT_TAC[RH_CLOCK_FORMULA_M_APPLY];
    REWRITE_TAC[SRING_SUM_DELTA; IN_CROSS] THEN ASM_SMT_TAC[RH_CLOCK_FORMULA_M_ENTRY]]);;

let RH_CLOCK_FORMULA_M_SANDWICH = prove
 (`!(r:R sring) (c:C->bool) M i j.
        FINITE c /\ M IN rh_clock_matrix r c /\ i IN c /\ j IN c
        ==> rh_clock_matrix_mul r c
              (rh_clock_matrix_mul r c
                 (rh_clock_matrix_single r c i i (sring_1 r)) M)
              (rh_clock_matrix_single r c j j (sring_1 r)) =
            rh_clock_matrix_single r c i j (M i j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_CLOCK_FORMULA_M_SINGLE_DIAG] THEN
  SUBGOAL_THEN
   `(!(i:C) k. (if k = i then sring_1 r else sring_0 r) IN sring_carrier r) /\
    (!i:C. rh_clock_matrix_diagonal r c (\k. if k = i then sring_1 r else sring_0 r)
           IN rh_clock_matrix (r:R sring) c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_DIAGONAL; SRING_0; SRING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`]
               RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_SRING];
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_SINGLE; RH_CLOCK_FORMULA_M_ENTRY];
    MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_MUL_DIAG; RH_CLOCK_FORMULA_M_SRING;
      RH_CLOCK_FORMULA_M_DIAG_MUL; RH_CLOCK_FORMULA_M_APPLY] THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_M_ENTRY; SRING_MUL_LID; SRING_MUL_RID; SRING_MUL_LZERO;
      SRING_MUL_RZERO]]);;

let RH_CLOCK_FORMULA_C_BASE_POW = prove
 (`!p (c:C->bool) n. 1 <= rh_clock_formula_setup_base p c EXP n`,
  ASM_SMT_TAC[EXP_EQ_0; RH_CLOCK_FORMULA_SETUP_BASE_GE]);;

let RH_CLOCK_FORMULA_C_POW_ADD = prove
 (`!d v w. 1 <= d ==> v EXP d + w EXP d <= (v + w) EXP d`,
  INDUCT_TAC THEN REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES; LE_REFL] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`v:num`; `w:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  TRANS_TAC LE_TRANS `(v + w) * (v EXP d + w EXP d)` THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL]);;

let RH_CLOCK_FORMULA_C_INCREASE = prove
 (`!p (c:C->bool) t v w ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) f.
        rh_clock_formula_cert p c t v ch x f /\ v <= w
        ==> rh_clock_formula_cert p c t w ch x f`,
  ASM_SMT_TAC[rh_clock_formula_cert; LE_TRANS; LE_MULT_RCANCEL; EXP_MONO_LE_IMP]);;

let RH_CLOCK_FORMULA_C_CONG = prove
 (`!p (c:C->bool) t v ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y f.
        rh_clock_formula_cert p c t v ch x f /\
        (!r TT. rh_clock_formula_input p c r TT ==> x r TT = y r TT)
        ==> rh_clock_formula_cert p c t v ch y f`,
  ASM_SMT_TAC[rh_clock_formula_cert]);;

let RH_CLOCK_FORMULA_C_REP_CONG = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y.
        rh_clock_formula_rep p c t n ch x /\
        (!r TT. rh_clock_formula_input p c r TT ==> x r TT = y r TT)
        ==> rh_clock_formula_rep p c t n ch y`,
  ASM_SMT_TAC[rh_clock_formula_rep; RH_CLOCK_FORMULA_C_CONG]);;

let RH_CLOCK_FORMULA_C_EVAL = prove
 (`!p (c:C->bool) t v ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) f r TT.
        FINITE c /\ rh_clock_formula_cert p c t v ch x f /\
        rh_clock_formula_input p c r TT
        ==> x r TT IN rh_clock_matrix r c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_cert] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_M_EVAL; rh_clock_formula_input]);;

let RH_CLOCK_FORMULA_C_ADD = prove
 (`!p (c:C->bool) t v w ch
    (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y f g.
        rh_clock_formula_cert p c t v ch x f /\
        rh_clock_formula_cert p c t w ch y g /\
        0 < rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_cert p c t (v + w) ch
              (\r TT. rh_clock_matrix_add r c (x r TT) (y r TT))
              (rh_clock_expr_add f g)`,
  ASM_SMT_TAC[rh_clock_formula_cert; rh_clock_formula_over; rh_clock_expr_deg;
    rh_clock_expr_homogeneous; rh_clock_expr_forces; rh_clock_expr_leaves;
    rh_clock_expr_mass; rh_clock_expr_eval; RH_CLOCK_FORMULA_C_POW_ADD]);;

let RH_CLOCK_FORMULA_C_MUL = prove
 (`!p (c:C->bool) t v ch ch'
    (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y f g.
        rh_clock_formula_cert p c t v ch x f /\
        rh_clock_formula_cert p c t v ch' y g
        ==> rh_clock_formula_cert p c t v (rh_clock_formula_charge_add ch ch')
              (\r TT. rh_clock_matrix_mul r c (x r TT) (y r TT))
              (rh_clock_expr_mul f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_formula_cert; rh_clock_formula_over;
              rh_clock_expr_deg; rh_clock_expr_homogeneous;
              rh_clock_expr_forces; rh_clock_expr_leaves; rh_clock_expr_mass;
              rh_clock_expr_eval; RH_CLOCK_FORMULA_CHARGE_ADD_DEG;
              RH_CLOCK_FORMULA_CHARGE_ADD_LOW; RH_CLOCK_FORMULA_CHARGE_ADD_SCALED;
              RH_CLOCK_FORMULA_CHARGE_ADD_FORCE] THEN
  ASM_SMT_TAC[EXP_ADD; LE_MULT2]);;

let RH_CLOCK_FORMULA_REP_WEAKEN = prove
 (`!p (c:C->bool) t n ch ch' (x:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_rep p c t n ch x /\
        rh_clock_formula_charge_deg ch <= rh_clock_formula_charge_deg ch' /\
        rh_clock_formula_charge_low ch <= rh_clock_formula_charge_low ch' /\
        rh_clock_formula_charge_scaled ch = rh_clock_formula_charge_scaled ch' /\
        (rh_clock_formula_charge_force ch' ==> rh_clock_formula_charge_force ch)
        ==> rh_clock_formula_rep p c t n ch' x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:(C,rh_clock_letter)rh_clock_expr`)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_SMT_TAC[rh_clock_formula_cert; RH_CLOCK_FORMULA_C_BASE_POW; LE_TRANS;
    LE_MULT_LCANCEL; LE_EXP]);;

let RH_CLOCK_FORMULA_REP_MONO = prove
 (`!p (c:C->bool) t n n' ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_rep p c t n ch x /\ n <= n'
        ==> rh_clock_formula_rep p c t n' ch x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN STRIP_TAC THEN
  EXISTS_TAC `f:(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_INCREASE; LE_EXP; RH_CLOCK_FORMULA_SETUP_BASE_GE]);;

let RH_CLOCK_FORMULA_C_ONE_LE = prove
 (`!v d. 1 <= v ==> 1 <= v EXP d`,
  REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN ARITH_TAC);;

let RH_CLOCK_FORMULA_REP_ZERO = prove
 (`!p (c:C->bool) t n ch.
        rh_clock_formula_setup p c t
        ==> rh_clock_formula_rep p c t n ch
              (\(r:R sring) TT. rh_clock_matrix_zero r c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  EXISTS_TAC `rh_clock_expr_diag (&0) (\i:C. F):(C,rh_clock_letter)rh_clock_expr` THEN
  REWRITE_TAC[rh_clock_formula_cert; rh_clock_formula_over; rh_clock_expr_deg;
              rh_clock_expr_homogeneous; rh_clock_expr_forces;
              rh_clock_expr_leaves; rh_clock_expr_mass; rh_clock_expr_eval;
              LE_0; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_FORMULA_C_ONE_LE; RH_CLOCK_FORMULA_C_BASE_POW];
    ASM_SIMP_TAC[rh_clock_matrix_diagonal; rh_clock_matrix_zero; COND_ID]]);;

let RH_CLOCK_FORMULA_C_REP_EVAL = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) r TT.
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x /\
        rh_clock_formula_input p c r TT
        ==> x r TT IN rh_clock_matrix r c`,
  REWRITE_TAC[rh_clock_formula_rep; rh_clock_formula_setup] THEN
  MESON_TAC[RH_CLOCK_FORMULA_C_EVAL]);;

let RH_CLOCK_FORMULA_C_SUM = prove
 (`!p (c:C->bool) t v ch (u:I->R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_setup p c t /\ 0 < rh_clock_formula_charge_deg ch
        ==> !s. FINITE s
                ==> ~(s = {}) /\
                    (!i. i IN s ==> ?f. rh_clock_formula_cert p c t v ch (u i) f)
                    ==> ?f. rh_clock_formula_cert p c t (v * CARD s) ch
                              (\r TT. sring_sum (rh_clock_matrix_sring r c) s
                                                (\i. u i r TT)) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`i0:I`; `s:I->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:I->bool = {}` THENL
   [EXISTS_TAC `f:(C,rh_clock_letter)rh_clock_expr` THEN
    ASM_SMT_TAC[CARD_SING; RH_CLOCK_FORMULA_C_CONG; SRING_SUM_SING;
      RH_CLOCK_MATRIX_SRING; RH_CLOCK_FORMULA_C_EVAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(C,rh_clock_letter)rh_clock_expr`) THEN
  EXISTS_TAC `rh_clock_expr_add f g:(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_SIMP_TAC[CARD_CLAUSES; MULT_CLAUSES] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_C_CONG THEN
  EXISTS_TAC `\(r:R sring) TT.
     rh_clock_matrix_add r c
       ((u:I->R sring->(rh_clock_letter->C->C->R)->C->C->R) i0 r TT)
       (sring_sum (rh_clock_matrix_sring r c) s (\i. u i r TT))` THEN
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_C_ADD; ETA_AX; SRING_SUM_CLAUSES; RH_CLOCK_MATRIX_SRING;
    RH_CLOCK_FORMULA_C_EVAL]);;

let RH_CLOCK_FORMULA_REP_SUM = prove
 (`!p (c:C->bool) t n ch (s:I->bool)
    (u:I->R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_setup p c t /\ FINITE s /\
        0 < rh_clock_formula_charge_deg ch /\
        CARD s <= rh_clock_formula_setup_base p c /\
        (!i. i IN s ==> rh_clock_formula_rep p c t n ch (u i))
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. sring_sum (rh_clock_matrix_sring r c) s
                                (\i. u i r TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  ASM_CASES_TAC `s:I->bool = {}` THENL
   [ASM_SIMP_TAC[RH_CLOCK_FORMULA_REP_ZERO;
      SRING_SUM_CLAUSES; RH_CLOCK_MATRIX_SRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`;
                 `rh_clock_formula_setup_base p (c:C->bool) EXP n`;
                 `ch:rh_clock_formula_charge`;
                 `u:I->R sring->(rh_clock_letter->C->C->R)->C->C->R`]
        RH_CLOCK_FORMULA_C_SUM) THEN
  ASM_REWRITE_TAC[GSYM rh_clock_formula_rep] THEN
  DISCH_THEN(MP_TAC o SPEC `s:I->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:(C,rh_clock_letter)rh_clock_expr`) THEN
  REWRITE_TAC[rh_clock_formula_rep] THEN
  EXISTS_TAC `f:(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_INCREASE; EXP; LE_MULT_LCANCEL]);;

let RH_CLOCK_FORMULA_REP_ADD = prove
 (`!p (c:C->bool) t n ch
    (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y.
        rh_clock_formula_setup p c t /\
        0 < rh_clock_formula_charge_deg ch /\
        rh_clock_formula_rep p c t n ch x /\
        rh_clock_formula_rep p c t n ch y
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. rh_clock_matrix_add r c (x r TT) (y r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:(C,rh_clock_letter)rh_clock_expr`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:(C,rh_clock_letter)rh_clock_expr`) THEN
  EXISTS_TAC `rh_clock_expr_add f g:(C,rh_clock_letter)rh_clock_expr` THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_C_INCREASE THEN
  EXISTS_TAC `rh_clock_formula_setup_base p (c:C->bool) EXP n +
              rh_clock_formula_setup_base p c EXP n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_FORMULA_C_ADD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ADD1; EXP] THEN
    MP_TAC(SPEC_ALL RH_CLOCK_FORMULA_SETUP_BASE_GE) THEN
    SPEC_TAC(`rh_clock_formula_setup_base p (c:C->bool) EXP n`,`v:num`) THEN
    SPEC_TAC(`rh_clock_formula_setup_base p (c:C->bool)`,`b:num`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `2 * v` THEN CONJ_TAC THENL
     [ARITH_TAC; REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC]]);;

let RH_CLOCK_FORMULA_REP_MUL = prove
 (`!p (c:C->bool) t n ch ch'
    (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) y.
        rh_clock_formula_setup p c t /\
        rh_clock_formula_rep p c t n ch x /\
        rh_clock_formula_rep p c t n ch' y
        ==> rh_clock_formula_rep p c t n (rh_clock_formula_charge_add ch ch')
              (\r TT. rh_clock_matrix_mul r c (x r TT) (y r TT))`,
  ASM_SMT_TAC[rh_clock_formula_rep; RH_CLOCK_FORMULA_C_MUL]);;

let RH_CLOCK_FORMULA_REP_DIAG = prove
 (`!p (c:C->bool) t n z (b:C->bool).
        rh_clock_formula_setup p c t /\ num_of_int(abs z) <= 1
        ==> rh_clock_formula_rep p c t n rh_clock_formula_charge_zero
              (\(r:R sring) TT.
                  rh_clock_matrix_diagonal r c
                    (\i. if b i then sring_of_int r z else sring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  EXISTS_TAC `rh_clock_expr_diag z (b:C->bool):(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_SMT_TAC[rh_clock_formula_cert; rh_clock_formula_over; rh_clock_expr_deg;
    rh_clock_expr_homogeneous; rh_clock_expr_leaves; rh_clock_expr_mass;
    rh_clock_expr_eval; RH_CLOCK_FORMULA_CHARGE_ZERO; EXP]);;

let RH_CLOCK_FORMULA_REP_ONE = prove
 (`!p (c:C->bool) t n.
        rh_clock_formula_setup p c t
        ==> rh_clock_formula_rep p c t n rh_clock_formula_charge_zero
              (\(r:R sring) TT. rh_clock_matrix_one r c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  EXISTS_TAC `rh_clock_expr_diag (&1) (\i:C. T):(C,rh_clock_letter)rh_clock_expr` THEN
  REWRITE_TAC[rh_clock_formula_cert; rh_clock_formula_over; rh_clock_expr_deg;
              rh_clock_expr_homogeneous; rh_clock_expr_leaves; rh_clock_expr_mass;
                rh_clock_expr_eval;
              RH_CLOCK_FORMULA_CHARGE_ZERO; LE_0; EXP; INT_ABS_NUM;
              NUM_OF_INT_OF_NUM; SRING_OF_INT_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[rh_clock_matrix_diagonal; rh_clock_matrix_one]);;

let RH_CLOCK_FORMULA_M_DIAG_CONST = prove
 (`!(r:R sring) (c:C->bool) a M.
        FINITE c /\ a IN sring_carrier r /\ M IN rh_clock_matrix r c
        ==> rh_clock_matrix_mul r c (rh_clock_matrix_diagonal r c (\i. a)) M =
            rh_clock_matrix_smul r c a M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`]
               RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  ASM_SIMP_TAC[RH_CLOCK_FORMULA_M_SRING; RH_CLOCK_MATRIX_SMUL; RH_CLOCK_MATRIX_DIAGONAL;
    RH_CLOCK_FORMULA_M_DIAG_MUL; RH_CLOCK_FORMULA_M_APPLY]);;

let RH_CLOCK_FORMULA_M_SMUL_NEG1 = prove
 (`!(r:R sring) (c:C->bool) M.
        FINITE c /\ M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c (sring_of_int r (--(&1))) M =
            rh_clock_matrix_neg r c M`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`]
               RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL; SRING_OF_INT; RH_CLOCK_FORMULA_M_SRING;
    RH_CLOCK_FORMULA_M_APPLY; RH_CLOCK_FORMULA_M_ENTRY; SRING_OF_INT_NEG; SRING_OF_INT_1;
    SRING_MUL_LNEG; SRING_1; SRING_MUL_LID]);;

let RH_CLOCK_FORMULA_REP_NEG = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R).
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x
        ==> rh_clock_formula_rep p c t n ch
              (\r TT. rh_clock_matrix_neg r c (x r TT))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `--(&1):int`; `\i:C. T`] RH_CLOCK_FORMULA_REP_DIAG) THEN
  ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM; LE_REFL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `rh_clock_formula_charge_zero`; `ch:rh_clock_formula_charge`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                     rh_clock_matrix_diagonal r c
                       (\i:C. sring_of_int r (--(&1)))`;
                 `x:R sring->(rh_clock_letter->C->C->R)->C->C->R`]
        RH_CLOCK_FORMULA_REP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RH_CLOCK_FORMULA_CHARGE_ADD_MONOID] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_CONG; RH_CLOCK_FORMULA_C_REP_EVAL;
    RH_CLOCK_FORMULA_M_DIAG_CONST; SRING_OF_INT; RH_CLOCK_FORMULA_M_SMUL_NEG1]);;

let RH_CLOCK_FORMULA_C_LEAVES_STEP = prove
 (`!b n d k. 1 <= b /\ k <= b EXP n * d ==> k <= b EXP (n + 1) * d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `b EXP n * d` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
  DISJ1_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = m * 1`] THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL]);;

let RH_CLOCK_FORMULA_C_MASS_STEP = prove
 (`!b n d a m.
        1 <= b /\ a <= b EXP d /\ m <= (b EXP n) EXP d
        ==> MAX 1 a * m <= (b EXP (n + 1)) EXP d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_EXP] THEN
  TRANS_TAC LE_TRANS `b EXP d * m` THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_ONE_LE; LE_MULT_LCANCEL]);;

let RH_CLOCK_FORMULA_REP_ZSMUL = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) z.
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x /\
        num_of_int(abs z) <=
        rh_clock_formula_setup_base p c EXP rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. rh_clock_matrix_smul r c (sring_of_int r z) (x r TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:(C,rh_clock_letter)rh_clock_expr`)
                    ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= rh_clock_formula_setup_base p (c:C->bool)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_CLOCK_FORMULA_SETUP_BASE_GE) THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `rh_clock_expr_mul (rh_clock_expr_diag z (\i:C. T)) f:
              (C,rh_clock_letter)rh_clock_expr` THEN
  UNDISCH_TAC `rh_clock_formula_cert p c t
                 (rh_clock_formula_setup_base p c EXP n) ch
                 (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) f` THEN
  REWRITE_TAC[rh_clock_formula_cert; rh_clock_formula_over; rh_clock_expr_deg;
              rh_clock_expr_homogeneous; rh_clock_expr_forces;
              rh_clock_expr_leaves; rh_clock_expr_mass; rh_clock_expr_eval;
              ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`; `rh_clock_formula_charge_scaled ch`] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    ASM_SMT_TAC[];
    MATCH_MP_TAC RH_CLOCK_FORMULA_C_LEAVES_STEP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RH_CLOCK_FORMULA_C_MASS_STEP THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_CLOCK_FORMULA_C_EVAL; rh_clock_formula_cert;
      RH_CLOCK_FORMULA_M_DIAG_CONST; SRING_OF_INT]]);;

let RH_CLOCK_FORMULA_REP_NSMUL = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R) k.
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x /\
        k <= rh_clock_formula_setup_base p c EXP rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. rh_clock_matrix_smul r c (sring_of_num r k) (x r TT))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `ch:rh_clock_formula_charge`;
                 `x:R sring->(rh_clock_letter->C->C->R)->C->C->R`;
                 `&k:int`] RH_CLOCK_FORMULA_REP_ZSMUL) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; SRING_OF_INT_OF_NUM]);;

let RH_CLOCK_FORMULA_C_BLOCK = prove
 (`!p (c:C->bool) t i j l P.
        rh_clock_formula_setup p c t /\ i IN c /\ j IN c /\
        l IN rh_clock_letters (rh_clock_params_big_b p) /\
        (P ==> rh_clock_formula_mark p t i j l)
        ==> rh_clock_formula_rep p c t 0
              (rh_clock_formula_charge_mk 1 (rh_clock_letter_cost l)
                                            (rh_clock_letter_scaled l) P)
              (\(r:R sring) TT. rh_clock_matrix_single r c i j (TT l i j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_formula_rep] THEN
  EXISTS_TAC `rh_clock_expr_block (i:C) j l:(C,rh_clock_letter)rh_clock_expr` THEN
  ASM_REWRITE_TAC[rh_clock_formula_cert; rh_clock_formula_over;
                  rh_clock_expr_deg; rh_clock_expr_homogeneous;
                  rh_clock_expr_forces; rh_clock_expr_leaves;
                  rh_clock_expr_mass; rh_clock_expr_eval;
                  rh_clock_formula_charge_deg; rh_clock_formula_charge_low;
                  rh_clock_formula_charge_scaled;
                  rh_clock_formula_charge_force; EXP; LE_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RH_CLOCK_FORMULA_C_MASK_BLOCKS = prove
 (`!p (c:C->bool) t n ch (M:R sring->(rh_clock_letter->C->C->R)->C->C->R) P.
        rh_clock_formula_setup p c t /\ 0 < rh_clock_formula_charge_deg ch /\
        (!r TT. rh_clock_formula_input p c r TT
                ==> M r TT IN rh_clock_matrix r c) /\
        (!i j. i IN c /\ j IN c /\ P i j
               ==> rh_clock_formula_rep p c t n ch
                     (\r TT. rh_clock_matrix_single r c i j (M r TT i j)))
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. rh_clock_mask r c P (M r TT))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_clock_formula_rep p c t (n + 1) ch
       (\(r:R sring) (TT:rh_clock_letter->C->C->R).
          sring_sum (rh_clock_matrix_sring r c) ((c:C->bool) CROSS c)
            (\ij. if P (FST ij) (SND ij)
                  then rh_clock_matrix_single r c (FST ij) (SND ij)
                         (M r TT (FST ij) (SND ij))
                  else rh_clock_matrix_zero r c))`
  MP_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_FORMULA_REP_SUM THEN ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS;
      GSYM EXP_2; RH_CLOCK_FORMULA_SETUP_BLOCKS_LE_BASE; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[RH_CLOCK_FORMULA_REP_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_CONG; RH_CLOCK_FORMULA_M_DECOMP]);;

let RH_CLOCK_FORMULA_REP_MASKED = prove
 (`!p (c:C->bool) t n ch (x:R sring->(rh_clock_letter->C->C->R)->C->C->R)
    (P:C->C->bool).
        rh_clock_formula_setup p c t /\ rh_clock_formula_rep p c t n ch x /\
        0 < rh_clock_formula_charge_deg ch
        ==> rh_clock_formula_rep p c t (n + 1) ch
              (\r TT. rh_clock_mask r c P (x r TT))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_setup]; ALL_TAC] THEN
  MATCH_MP_TAC RH_CLOCK_FORMULA_C_MASK_BLOCKS THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RH_CLOCK_FORMULA_C_REP_EVAL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k:C. rh_clock_formula_rep p c t n rh_clock_formula_charge_zero
            (\(r:R sring) (TT:rh_clock_letter->C->C->R).
               rh_clock_matrix_single r c k k (sring_1 r))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RH_CLOCK_FORMULA_M_SINGLE_DIAG] THEN
    MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                   `&1:int`; `\i:C. i = k`] RH_CLOCK_FORMULA_REP_DIAG) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; LE_REFL; SRING_OF_INT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `rh_clock_formula_charge_zero`; `ch:rh_clock_formula_charge`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                     rh_clock_matrix_single r c (i:C) i (sring_1 r)`;
                 `x:R sring->(rh_clock_letter->C->C->R)->C->C->R`]
        RH_CLOCK_FORMULA_REP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RH_CLOCK_FORMULA_CHARGE_ADD_MONOID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `n:num`;
                 `ch:rh_clock_formula_charge`; `rh_clock_formula_charge_zero`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                     rh_clock_matrix_mul r c
                       (rh_clock_matrix_single r c (i:C) i (sring_1 r))
                       ((x:R sring->(rh_clock_letter->C->C->R)->C->C->R) r TT)`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                     rh_clock_matrix_single r c (j:C) j (sring_1 r)`]
        RH_CLOCK_FORMULA_REP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 RH_CLOCK_FORMULA_CHARGE_ADD_MONOID)] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_CONG; RH_CLOCK_FORMULA_M_SANDWICH;
    RH_CLOCK_FORMULA_C_REP_EVAL]);;

let RH_CLOCK_FORMULA_REP_LETTER = prove
 (`!p (c:C->bool) t l.
        rh_clock_formula_setup p c t /\
        l IN rh_clock_letters (rh_clock_params_big_b p)
        ==> rh_clock_formula_rep p c t 1
              (rh_clock_formula_charge_mk 1 (rh_clock_letter_cost l)
                                            (rh_clock_letter_scaled l) F)
              (\(r:R sring) TT. TT l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `0`;
                 `rh_clock_formula_charge_mk 1 (rh_clock_letter_cost l)
                                               (rh_clock_letter_scaled l) F`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R). TT l`;
                 `\i:C j:C. T`] RH_CLOCK_FORMULA_C_MASK_BLOCKS) THEN
  REWRITE_TAC[rh_clock_formula_charge_deg; ARITH] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_clock_formula_input; RH_CLOCK_FORMULA_C_BLOCK];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_CLOCK_FORMULA_C_REP_CONG; rh_clock_formula_input;
    RH_CLOCK_MATRIX_EQ_ENTRIES; RH_CLOCK_MASK; RH_CLOCK_MASK_APPLY]);;

let RH_CLOCK_FORMULA_REP_MASKED_PAD = prove
 (`!p (c:C->bool) t j.
        rh_clock_formula_setup p c t /\ j < rh_clock_params_big_b p
        ==> rh_clock_formula_rep p c t 1 (rh_clock_formula_charge_mk 1 0 1 T)
              (\(r:R sring) TT.
                  rh_clock_mask r c
                    (\i i'. rh_clock_params_a p <= t i - t i')
                    (TT (rh_clock_letter_pad j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_clock_letter_pad j IN
                rh_clock_letters (rh_clock_params_big_b p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_clock_letters];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`; `0`;
                 `rh_clock_formula_charge_mk 1 0 1 T`;
                 `\(r:R sring) (TT:rh_clock_letter->C->C->R).
                     TT (rh_clock_letter_pad j)`;
                 `\i:C i':C. rh_clock_params_a p <= t i - t i'`]
        RH_CLOCK_FORMULA_C_MASK_BLOCKS) THEN
  REWRITE_TAC[rh_clock_formula_charge_deg; ARITH] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[rh_clock_formula_input] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`i:C`; `k:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:rh_clock_params`; `c:C->bool`; `t:C->real`;
                   `i:C`; `k:C`; `rh_clock_letter_pad j`; `T`]
          RH_CLOCK_FORMULA_C_BLOCK) THEN
    ASM_SMT_TAC[rh_clock_letter_cost; rh_clock_letter_scaled; rh_clock_formula_mark;
      rh_clock_letter_is_pad]]);;
