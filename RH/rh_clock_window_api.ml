(* ========================================================================= *)
(* Clock letters and the correction matrix interface: the alphabet of one    *)
(* job, block masks, graded pots of matrices, the window test and the        *)
(* tag-verification criterion rh_clock_criterion of the clock correction     *)
(* circuit.                                                                  *)
(*                                                                           *)
(* Encoding. Rings and matrices are as in RH/rh_clock_formula_expr.ml: an    *)
(* sring r (a ring that need not be commutative) and matrices over a finite  *)
(* cell set c, with the operations rh_clock_matrix_add, _mul, _neg. The      *)
(* letters (bit, low j, pad j) are the type rh_clock_letter with             *)
(* constructors rh_clock_letter_bit, rh_clock_letter_low j and               *)
(* rh_clock_letter_pad j; the letters of the alphabet with B chunks are the  *)
(* set rh_clock_letters B (indices j < B). Functions on the letters are      *)
(* functions on rh_clock_letter, relevant on rh_clock_letters B.             *)
(* RH_CLOCK_LETTER_CARD says that rh_clock_letters B is finite, with its     *)
(* cardinality.                                                              *)
(*                                                                           *)
(* The mask of p is rh_clock_mask r c p, with RH_CLOCK_MASK_APPLY and the    *)
(* additivity (RH_CLOCK_MASK_ADD, RH_CLOCK_MASK_ZERO). A pot (graded         *)
(* additive subgroups of matrices with four properties) is a function        *)
(* gr:num->num->(C->C->R)->bool with the predicate rh_clock_pot r c gr. The  *)
(* window test (the data chunk, lo, mid, hi, pool with their conditions) is  *)
(* the predicate rh_clock_window_test on the parameters and the data, and    *)
(* rh_clock_criterion quantifies over pots gr with rh_clock_pot r c gr and   *)
(* asks for the conclusion when some data satisfy the window test.           *)
(*                                                                           *)
(* The typing is explicit: chunk < B; the pool and the letter matrices on    *)
(* rh_clock_letters B are matrices over c; a difference is the sum with the  *)
(* negation; the entry condition of rh_clock_criterion is for cells i, j in  *)
(* c. The letter matrices are TT (T is a HOL constant).                      *)
(*                                                                           *)
(* Priority: prioritize_real (times t are real); naturals are typed.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_expr.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Letters.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_clock_letter_INDUCT,rh_clock_letter_RECURSION = define_type
 "rh_clock_letter = rh_clock_letter_bit
                  | rh_clock_letter_low num
                  | rh_clock_letter_pad num";;

let rh_clock_letters = new_definition
 `rh_clock_letters (B:num) =
        rh_clock_letter_bit INSERT
        ({rh_clock_letter_low j | j < B} UNION
         {rh_clock_letter_pad j | j < B})`;;

let rh_clock_letter_scaled = define
 `(rh_clock_letter_scaled rh_clock_letter_bit = 0) /\
  (rh_clock_letter_scaled (rh_clock_letter_low j) = 1) /\
  (rh_clock_letter_scaled (rh_clock_letter_pad j) = 1)`;;

let rh_clock_letter_cost = define
 `(rh_clock_letter_cost rh_clock_letter_bit = 0) /\
  (rh_clock_letter_cost (rh_clock_letter_low j) = 1) /\
  (rh_clock_letter_cost (rh_clock_letter_pad j) = 0)`;;

let rh_clock_letter_is_pad = new_definition
 `rh_clock_letter_is_pad (x:rh_clock_letter) <=>
        ?j. x = rh_clock_letter_pad j`;;

let RH_CLOCK_LETTER_DISTINCT = prove
 (`(!j. ~(rh_clock_letter_bit = rh_clock_letter_low j)) /\
   (!j. ~(rh_clock_letter_bit = rh_clock_letter_pad j)) /\
   (!i j. ~(rh_clock_letter_low i = rh_clock_letter_pad j)) /\
   (!i j. rh_clock_letter_low i = rh_clock_letter_low j <=> i = j) /\
   (!i j. rh_clock_letter_pad i = rh_clock_letter_pad j <=> i = j)`,
  REWRITE_TAC[distinctness "rh_clock_letter"; injectivity "rh_clock_letter"]);;

let RH_CLOCK_LETTER_CARD = prove
 (`!B. FINITE (rh_clock_letters B) /\ CARD (rh_clock_letters B) = 2 * B + 1`,
  GEN_TAC THEN REWRITE_TAC[rh_clock_letters] THEN
  SUBGOAL_THEN
   `{rh_clock_letter_low j | j < B} = IMAGE rh_clock_letter_low {j | j < B} /\
    {rh_clock_letter_pad j | j < B} = IMAGE rh_clock_letter_pad {j | j < B}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT;
    CARD_CLAUSES; IN_UNION; IN_IMAGE; RH_CLOCK_LETTER_DISTINCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; EXTENSION; IN_INTER; IN_IMAGE;
      NOT_IN_EMPTY] THEN
    MESON_TAC[RH_CLOCK_LETTER_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[CARD_IMAGE_INJ; FINITE_NUMSEG_LT; RH_CLOCK_LETTER_DISTINCT;
           CARD_NUMSEG_LT] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Masks.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_clock_mask = new_definition
 `rh_clock_mask (r:R sring) (c:C->bool) (p:C->C->bool) (M:C->C->R) =
        RESTRICTION c (\i. RESTRICTION c (\j. if p i j then M i j
                                              else sring_0 r))`;;

let RH_CLOCK_MASK_APPLY = prove
 (`!(r:R sring) (c:C->bool) p M i j.
        i IN c /\ j IN c
        ==> rh_clock_mask r c p M i j = if p i j then M i j else sring_0 r`,
  SIMP_TAC[rh_clock_mask; RESTRICTION]);;

let RH_CLOCK_MASK = prove
 (`!(r:R sring) (c:C->bool) p M.
        M IN rh_clock_matrix r c
        ==> rh_clock_mask r c p M IN rh_clock_matrix r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_mask] THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
  ASM_SMT_TAC[SRING_0; RH_CLOCK_MATRIX_IN]);;

let RH_CLOCK_MASK_ADD = prove
 (`!(r:R sring) (c:C->bool) p M N.
        M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c
        ==> rh_clock_mask r c p (rh_clock_matrix_add r c M N) =
            rh_clock_matrix_add r c (rh_clock_mask r c p M)
                                    (rh_clock_mask r c p N)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  ASM_SMT_TAC[RH_CLOCK_MASK; RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MASK_APPLY;
    RH_CLOCK_MATRIX_APPLY; SRING_ADD_LZERO; SRING_0]);;

let RH_CLOCK_MASK_ZERO = prove
 (`!(r:R sring) (c:C->bool) p.
        rh_clock_mask r c p (rh_clock_matrix_zero r c) =
        rh_clock_matrix_zero r c`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
  SIMP_TAC[RH_CLOCK_MASK; RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MASK_APPLY;
    RH_CLOCK_MATRIX_APPLY; COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* Pots: graded additive subgroups of matrices.                              *)
(* ------------------------------------------------------------------------- *)

let rh_clock_pot = new_definition
 `rh_clock_pot (r:R sring) (c:C->bool) (gr:num->num->(C->C->R)->bool) <=>
        (!d h. gr d h SUBSET rh_clock_matrix r c /\
               rh_clock_matrix_zero r c IN gr d h /\
               (!x y. x IN gr d h /\ y IN gr d h
                      ==> rh_clock_matrix_add r c x y IN gr d h) /\
               (!x. x IN gr d h ==> rh_clock_matrix_neg r c x IN gr d h)) /\
        (!d e h g. d <= e /\ g <= h ==> gr d h SUBSET gr e g) /\
        rh_clock_matrix_one r c IN gr 0 0 /\
        (!d e h g x y. x IN gr d h /\ y IN gr e g
                       ==> rh_clock_matrix_mul r c x y IN gr (d + e) (h + g)) /\
        (!d h p x. x IN gr d h ==> rh_clock_mask r c p x IN gr d h)`;;

(* ------------------------------------------------------------------------- *)
(* The window test and the criterion.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_clock_window_test = new_definition
 `rh_clock_window_test (r:R sring) (c:C->bool) (t:C->real) (a:real) (b:real)
                       (m:num) (B:num) (TT:rh_clock_letter->C->C->R)
                       (gr:num->num->(C->C->R)->bool)
                       (chunk:num) (lo:C->C->R) (mid:C->C->R) (hi:C->C->R)
                       (pool:(C->C->R)->bool) <=>
        chunk < B /\
        pool SUBSET rh_clock_matrix r c /\
        (!x y. x IN pool /\ y IN pool
               ==> rh_clock_matrix_mul r c x y = rh_clock_matrix_mul r c y x) /\
        (!x. x IN rh_clock_letters B ==> TT x IN pool) /\
        lo IN pool /\ mid IN pool /\ hi IN pool /\
        rh_clock_matrix_mul r c (TT rh_clock_letter_bit)
                                (TT rh_clock_letter_bit) =
        TT rh_clock_letter_bit /\
        (!j. j < B
             ==> rh_clock_matrix_add r c (TT (rh_clock_letter_low j))
                   (rh_clock_matrix_neg r c (TT (rh_clock_letter_pad j))) =
                 TT rh_clock_letter_bit) /\
        rh_clock_matrix_add r c (rh_clock_matrix_add r c lo mid) hi =
        TT (rh_clock_letter_low chunk) /\
        (!x. x IN rh_clock_letters B ==> TT x IN gr 1 0) /\
        lo IN gr 1 0 /\ mid IN gr 1 1 /\ hi IN gr 1 0 /\
        rh_clock_mask r c (\i j. a <= t i - t j) lo IN gr 1 m /\
        rh_clock_mask r c (\i j. t i - t j < b) hi IN gr 1 m`;;

let rh_clock_criterion = new_definition
 `rh_clock_criterion (r:R sring) (c:C->bool) (t:C->real) (a:real) (b:real)
                     (m:num) (k:num) (B:num) (TT:rh_clock_letter->C->C->R)
                     (corr:C->C->R) <=>
        !gr. rh_clock_pot r c gr /\
             (?chunk lo mid hi pool.
                 rh_clock_window_test r c t a b m B TT gr chunk lo mid hi pool)
             ==> ?x y. x IN gr (2 * k) m /\ y IN gr (2 * k) 0 /\
                       rh_clock_matrix_add r c (TT rh_clock_letter_bit)
                         (rh_clock_matrix_neg r c corr) =
                       rh_clock_matrix_add r c x y /\
                       !i j. i IN c /\ j IN c /\ ~(y i j = sring_0 r)
                             ==> t i - t j < &2 * &k * a`;;
