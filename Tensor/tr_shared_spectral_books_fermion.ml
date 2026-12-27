(* ========================================================================= *)
(* Fermionic states, their doubled energy, the integral crossing identity    *)
(* and its factorization through two channels                                *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_INTEGRAL_FACTORS), the Pascal    *)
(* minors and the unimodularity of the fermion pairing                       *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_LEFT_INVERSE), the integer      *)
(* modes of normal ordered fields, and the Laurent polynomial entries of     *)
(* mixed normal products                                                     *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_ONE_VARIABLE).  Part of    *)
(* the shifted crossing proof.                                               *)
(*                                                                           *)
(*   tr_shared_spectral_books_fermion_weight s                               *)
(*                     sum of 2 i + 1 over the modes i of the state s        *)
(*   tr_shared_spectral_books_fermion_states b                               *)
(*                     the finite states of weight at most b (an integer)    *)
(*   tr_shared_spectral_books_fermion_label h                                *)
(*                     the nonempty states of weight at most h               *)
(*   tr_shared_spectral_books_fermion_order w v                              *)
(*                     (w + v) DIV 2 - 1                                     *)
(*   tr_shared_spectral_books_fermion_multiplier l a                         *)
(*                     the signed binomial (-1)^a binom(l,a)                 *)
(*   tr_shared_spectral_books_fermion_coefficient_identity c y               *)
(*                     the integral coefficient identity                     *)
(*   tr_shared_spectral_books_fermion_factors_entry p m pl pr ml mr i j a b  *)
(*                     entry of a factorization through the channels p and m *)
(*   tr_shared_spectral_books_fermion_channel h k                            *)
(*                     tags (card, weight), multiplier exponent, and an      *)
(*                     element of k                                          *)
(*   tr_shared_spectral_books_fermion_order_emb s,                           *)
(*   tr_shared_spectral_books_fermion_sort s                                 *)
(*                     increasing enumeration and sorted list of a finite    *)
(*                     set of numbers                                        *)
(*   tr_shared_spectral_books_fermion_state_minor f s t, _pascal_minor,      *)
(*   _pairing_sign, _pairing, _wedge_sign r s, _negative_choose r j,         *)
(*   _list_mode l b x y, _block_mode s, _list_weight l                       *)
(*   tr_shared_spectral_books_fermion_truncated_rhs i j x y s n              *)
(*                     the right side of the coefficient identity of         *)
(*                     tr_shared_spectral_books_fermion_block_mode at i, j,  *)
(*                     x, y, s with the outer sum over 0..l, l =             *)
(*                     tr_shared_spectral_books_fermion_order of the weights *)
(*                     of i and j, and the inner sums over the subsets of    *)
(*                     {r | r < n}.  For finite i, j, x, y with i nonempty   *)
(*                     and CARD i = CARD j it is                             *)
(*                     tr_shared_spectral_books_fermion_pairing i j *        *)
(*                     (if x = y then 1 else 0) for all large n: theorem     *)
(*                     TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_IDENTITY   *)
(*                     of Tensor/tr_shared_spectral_books_extraction.ml      *)
(*   tr_shared_spectral_books_fermion_field_exponent, _creation_coeff,       *)
(*   _annihilation_coeff, _mixed_normal l x y, _mode_degree l x y            *)
(* Laurent polynomials over the integers:                                    *)
(*   tr_shared_spectral_books_laurent_ring                                   *)
(*                     the ring of integer sequences int->int of finite      *)
(*                     support, with the convolution product; the            *)
(*                     coefficient of T^s of p is p s                        *)
(*   tr_shared_spectral_books_laurent_mono c d                               *)
(*                     the monomial c T^d                                    *)
(*   tr_shared_spectral_books_laurent_clear l                                *)
(*                     the power (1 - T)^l                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A state is a set s:num->bool; FINITE s is a hypothesis where it        *)
(*    matters (several statements are false for infinite sets, whose sums    *)
(*    are zero or unspecified).  Sets of states are sets of sets; the labels *)
(*    and the states with modes below n are sets, and their elements carry   *)
(*    the membership hypotheses.  The numbers up to h are the numseg 0..h,   *)
(*    the numbers below n are the set of the r with r < n, and its subsets   *)
(*    are the k with k SUBSET that set.                                      *)
(*  - Integer matrices indexed by labels are functions on labels; the        *)
(*    equation B C = 1 is stated entrywise with isum over the labels.        *)
(*    Determinants are ring_det integer_ring over the numbers below CARD s.  *)
(*  - A factorization is given by its four functions pl, pr, ml, mr, and     *)
(*    tr_shared_spectral_books_fermion_factors_entry takes the two finite    *)
(*    channels p, m as arguments.  A channel is the set                      *)
(*    tr_shared_spectral_books_fermion_channel h k of tuples                 *)
(*    ((card,weight),(exponent,element)).                                    *)
(*  - In TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_INTEGRAL_FACTORS the        *)
(*    hypothesis that c vanishes between states of different cardinalities   *)
(*    is asked for labels only.                                              *)
(*  - The sets of states of the two channels are written out as              *)
(*    tr_shared_spectral_books_fermion_states (&e + &h + &2 * s) and         *)
(*    tr_shared_spectral_books_fermion_states (&e + &h - &2 * s).            *)
(*  - Laurent polynomials are represented by their coefficient sequences;    *)
(*    the monomial c T^d is tr_shared_spectral_books_laurent_mono c d, and   *)
(*    the ring operations are those of                                       *)
(*    tr_shared_spectral_books_laurent_ring.                                 *)
(*  - Auxiliary lemmas: TR_SHARED_SPECTRAL_BOOKS_FERMION_SPLIT_ENTRY, the    *)
(*    Pascal Gram and triangularity lemmas (_PASCAL_GRAM_ENTRY,              *)
(*    _PASCAL_GRAM_MINOR, _DET_WEIGHT_TRIANGULAR, _PASCAL_MINOR_DET_LABEL,   *)
(*    _PAIRING_GRAM_LABEL), _STATES_SUBSET, and the bookkeeping of the       *)
(*    weights (_WEIGHT_ALT, _TWO_MUL_ORDER_ADD).                             *)
(*                                                                           *)
(* Arithmetic: num and int, and the integer sequences of the Laurent ring.   *)
(* The file sets prioritize_int() in its preamble and annotates the types of *)
(* its numeric variables anyway.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 97 of the 102 theorems of this file are kept. *)

type_invention_error := false;;
needs "Library/rmatrix_cauchy_binet.ml";;
needs "Tensor/tr_shared_compound.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The energy grading of integral fermionic states.                          *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_weight = new_definition
 `tr_shared_spectral_books_fermion_weight (s:num->bool) =
        nsum s (\i. 2 * i + 1)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LT_WEIGHT = prove
 (`!(s:num->bool) i.
        FINITE s /\ i IN s ==> i < tr_shared_spectral_books_fermion_weight s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_weight] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 * i + 1` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\i:num. 2 * i + 1`; `s:num->bool`; `i:num`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_LE_WEIGHT = prove
 (`!s:num->bool.
        FINITE s ==> CARD s <= tr_shared_spectral_books_fermion_weight s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_weight] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN MATCH_MP_TAC NSUM_LE THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let tr_shared_spectral_books_fermion_states = new_definition
 `tr_shared_spectral_books_fermion_states (b:int) =
        {s:num->bool | FINITE s /\
                       &(tr_shared_spectral_books_fermion_weight s) <= b}`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES = prove
 (`!(s:num->bool) (b:int).
        s IN tr_shared_spectral_books_fermion_states b <=>
        FINITE s /\ &(tr_shared_spectral_books_fermion_weight s) <= b`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_states; IN_ELIM_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES = prove
 (`!b:int. FINITE(tr_shared_spectral_books_fermion_states b)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{s:num->bool | s SUBSET {i:num | i < num_of_int(max b (&0))}}` THEN
  SIMP_TAC[FINITE_POWERSET; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; tr_shared_spectral_books_fermion_states; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LT_WEIGHT]);;

let tr_shared_spectral_books_fermion_label = new_definition
 `tr_shared_spectral_books_fermion_label (h:num) =
        tr_shared_spectral_books_fermion_states (&h) DELETE {}`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EMPTY_MEM_STATES_NAT = prove
 (`!h:num. {} IN tr_shared_spectral_books_fermion_states (&h)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_states; IN_ELIM_THM; FINITE_EMPTY;
              tr_shared_spectral_books_fermion_weight; NSUM_CLAUSES; INT_POS]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL = prove
 (`!h:num. FINITE(tr_shared_spectral_books_fermion_label h)`,
  SIMP_TAC[tr_shared_spectral_books_fermion_label; FINITE_DELETE;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_NONEMPTY = prove
 (`!(h:num) (i:num->bool).
        i IN tr_shared_spectral_books_fermion_label h ==> ~(i = {})`,
  SIMP_TAC[tr_shared_spectral_books_fermion_label; IN_DELETE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE = prove
 (`!(h:num) (i:num->bool).
        i IN tr_shared_spectral_books_fermion_label h
        ==> FINITE i /\ tr_shared_spectral_books_fermion_weight i <= h`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_label; IN_DELETE;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES; INT_OF_NUM_LE] THEN
  MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_LABEL = prove
 (`!h:num.
        CARD(tr_shared_spectral_books_fermion_label h) =
        CARD(tr_shared_spectral_books_fermion_states (&h)) - 1`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_label] THEN
  SIMP_TAC[CARD_DELETE; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_EMPTY_MEM_STATES_NAT]);;

(* ------------------------------------------------------------------------- *)
(* Factoring the coefficients of the integral crossing identity through two  *)
(* channels.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_order = new_definition
 `tr_shared_spectral_books_fermion_order (w:num) (v:num) = (w + v) DIV 2 - 1`;;

let tr_shared_spectral_books_fermion_multiplier = new_definition
 `tr_shared_spectral_books_fermion_multiplier (l:num) (a:num) =
        (--(&1):int) pow a * &(binom(l,a))`;;

let tr_shared_spectral_books_fermion_coefficient_identity = new_definition
 `tr_shared_spectral_books_fermion_coefficient_identity
     (c:(num->bool)->(num->bool)->int)
     (y:(num->bool)->int->(num->bool)->(num->bool)->int) <=>
  !(h:num) (e:num) (s:int) (i:num->bool) (j:num->bool) (a:num->bool) (b:num->bool).
     i IN tr_shared_spectral_books_fermion_label h /\
     j IN tr_shared_spectral_books_fermion_label h /\
     CARD i = CARD j /\
     a IN tr_shared_spectral_books_fermion_states (&e) /\
     b IN tr_shared_spectral_books_fermion_states (&e)
     ==> let l = tr_shared_spectral_books_fermion_order
                   (tr_shared_spectral_books_fermion_weight i)
                   (tr_shared_spectral_books_fermion_weight j) in
         c i j * (if a = b then &1 else &0) =
         isum (0..h)
           (\n. tr_shared_spectral_books_fermion_multiplier l n *
                (isum (tr_shared_spectral_books_fermion_states (&e + &h + &2 * s))
                   (\k. y i (--s - &1 - &l + &n) a k * y j (s - &n) k b) -
                 (--(&1):int) pow (CARD i * CARD j) *
                 isum (tr_shared_spectral_books_fermion_states (&e + &h - &2 * s))
                   (\k. y j (s - &n) a k * y i (--s - &1 - &l + &n) k b)))`;;

let tr_shared_spectral_books_fermion_factors_entry = new_definition
 `tr_shared_spectral_books_fermion_factors_entry
     (p:P->bool) (m:M->bool)
     (pl:L->A->P->int) (pr:L->A->P->int) (ml:L->A->M->int) (mr:L->A->M->int)
     (i:L) (j:L) (a:A) (b:A) =
  isum p (\k. pl i a k * pr j b k) + isum m (\k. ml i b k * mr j a k)`;;

let tr_shared_spectral_books_fermion_channel = new_definition
 `tr_shared_spectral_books_fermion_channel (h:num) (k:K->bool) =
        {((t1,t2),(n,x)) | t1 <= h /\ t2 <= h /\ n <= h /\ x IN k}`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_CHANNEL = prove
 (`!(h:num) (k:K->bool).
        FINITE k
        ==> FINITE(tr_shared_spectral_books_fermion_channel h k) /\
            CARD(tr_shared_spectral_books_fermion_channel h k) =
            (h + 1) EXP 3 * CARD k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_shared_spectral_books_fermion_channel h (k:K->bool) =
                ((0..h) CROSS (0..h)) CROSS ((0..h) CROSS k)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_channel; EXTENSION;
                FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_NUMSEG; PAIR_EQ;
                LE_0] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS; FINITE_NUMSEG; CARD_NUMSEG] THEN
    REWRITE_TAC[SUB_0] THEN CONV_TAC NUM_RING]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) f.
        FINITE s /\ FINITE t
        ==> isum (s CROSS t) f = isum s (\a. isum t (\b. f(a,b)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ISUM_ISUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CHANNEL_SUM = prove
 (`!h (k:K->bool) f.
        FINITE k
        ==> isum (tr_shared_spectral_books_fermion_channel h k) f =
            isum (0..h) (\t1. isum (0..h) (\t2. isum (0..h) (\n.
              isum k (\x. f((t1,t2),(n,x))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_shared_spectral_books_fermion_channel h (k:K->bool) =
                ((0..h) CROSS (0..h)) CROSS ((0..h) CROSS k)` SUBST1_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_channel; EXTENSION;
                FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_NUMSEG; PAIR_EQ;
                LE_0] THEN
    MESON_TAC[];
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_CROSS; FINITE_CROSS;
                 FINITE_NUMSEG]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_COND = prove
 (`!(s:A->bool) p f. isum s (\x. if p then f x else &0) = if p then isum s f else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ETA_AX; ISUM_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_MUL2 = prove
 (`!p q (a:int) b.
        (if p then a else &0) * (if q then b else &0) =
        if q then (if p then a * b else &0) else &0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_CASES_TAC `q:bool` THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_MUL_R = prove
 (`!p (x:int) y. x * (if p then y else &0) = if p then x * y else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_CONJ = prove
 (`!p q (x:int). (if p /\ q then x else &0) = (if p then if q then x else &0 else &0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN ASM_CASES_TAC `q:bool` THEN
  ASM_REWRITE_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SPLIT_ENTRY = prove
 (`!(c:(num->bool)->(num->bool)->int)
    (y:(num->bool)->int->(num->bool)->(num->bool)->int)
    (h:num) (e:num) (s:int)
    (spl:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int)
    (spr:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int)
    (sml:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int)
    (smr:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int)
    l j a b.
        tr_shared_spectral_books_fermion_coefficient_identity c y /\
        (!i j. i IN tr_shared_spectral_books_fermion_label h /\
               j IN tr_shared_spectral_books_fermion_label h /\
               ~(CARD i = CARD j)
               ==> c i j = &0) /\
        (!l a t1 t2 n x.
           spl l a ((t1,t2),(n,x)) =
           if CARD l = t1
           then tr_shared_spectral_books_fermion_multiplier
                  (tr_shared_spectral_books_fermion_order
                     (tr_shared_spectral_books_fermion_weight l) t2) n *
                y l (--s - &1 - &(tr_shared_spectral_books_fermion_order
                                    (tr_shared_spectral_books_fermion_weight l) t2) + &n)
                  a x
           else &0) /\
        (!j b t1 t2 n x.
           spr j b ((t1,t2),(n,x)) =
           if t1 = CARD j /\ t2 = tr_shared_spectral_books_fermion_weight j
           then y j (s - &n) x b else &0) /\
        (!l b t1 t2 n x.
           sml l b ((t1,t2),(n,x)) =
           if CARD l = t1
           then --(tr_shared_spectral_books_fermion_multiplier
                     (tr_shared_spectral_books_fermion_order
                        (tr_shared_spectral_books_fermion_weight l) t2) n) *
                (--(&1)) pow (CARD l * t1) *
                y l (--s - &1 - &(tr_shared_spectral_books_fermion_order
                                    (tr_shared_spectral_books_fermion_weight l) t2) + &n)
                  x b
           else &0) /\
        (!j a t1 t2 n x.
           smr j a ((t1,t2),(n,x)) =
           if t1 = CARD j /\ t2 = tr_shared_spectral_books_fermion_weight j
           then y j (s - &n) a x else &0) /\
        l IN tr_shared_spectral_books_fermion_label h /\
        j IN tr_shared_spectral_books_fermion_label h /\
        a IN tr_shared_spectral_books_fermion_states (&e) /\
        b IN tr_shared_spectral_books_fermion_states (&e)
        ==> isum (tr_shared_spectral_books_fermion_channel h
                    (tr_shared_spectral_books_fermion_states (&e + &h + &2 * s)))
                 (\k. spl l a k * spr j b k) +
            isum (tr_shared_spectral_books_fermion_channel h
                    (tr_shared_spectral_books_fermion_states (&e + &h - &2 * s)))
                 (\k. sml l b k * smr j a k) =
            c l j * (if a = b then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CHANNEL_SUM;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES] THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_MUL2;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_CONJ;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_MUL_R] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_COND] THEN
  REWRITE_TAC[ISUM_DELTA_GEN; IN_NUMSEG; LE_0] THEN
  MP_TAC(SPECL [`h:num`; `j:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `CARD(j:num->bool) <= h` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_shared_spectral_books_fermion_weight j` THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_LE_WEIGHT];
    ALL_TAC] THEN
  ASM_CASES_TAC `CARD(l:num->bool) = CARD(j:num->bool)` THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:num`; `e:num`; `s:int`; `l:num->bool`;
                                `j:num->bool`; `a:num->bool`; `b:num->bool`] o
    REWRITE_RULE[tr_shared_spectral_books_fermion_coefficient_identity]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_COND_MUL_R] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[GSYM ISUM_ADD; FINITE_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_SUB_LDISTRIB; GSYM ISUM_LMUL] THEN
  MATCH_MP_TAC(INT_ARITH `a:int = a' /\ b = --b' ==> a + b = a' - b'`) THEN
  ASM_SMT_TAC[ISUM_NEG; ISUM_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_SWAP_ADD = prove
 (`!(p:A->bool) (m:C->bool) (l:B->bool) (f:A->B->int) (g:C->B->int).
        FINITE p /\ FINITE m /\ FINITE l
        ==> isum p (\k. isum l (f k)) + isum m (\k. isum l (g k)) =
            isum l (\x. isum p (\k. f k x) + isum m (\k. g k x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B->int`; `p:A->bool`; `l:B->bool`] ISUM_SWAP) THEN
  MP_TAC(ISPECL [`g:C->B->int`; `m:C->bool`; `l:B->bool`] ISUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM ISUM_ADD]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_EXISTS_INTEGRAL_FACTORS = prove
 (`!(c:(num->bool)->(num->bool)->int)
    (y:(num->bool)->int->(num->bool)->(num->bool)->int)
    (h:num) (e:num) (s:int) (bm:(num->bool)->(num->bool)->int).
        tr_shared_spectral_books_fermion_coefficient_identity c y /\
        (!i j. i IN tr_shared_spectral_books_fermion_label h /\
               j IN tr_shared_spectral_books_fermion_label h /\
               ~(CARD i = CARD j)
               ==> c i j = &0) /\
        (!i j. i IN tr_shared_spectral_books_fermion_label h /\
               j IN tr_shared_spectral_books_fermion_label h
               ==> isum (tr_shared_spectral_books_fermion_label h)
                     (\l. bm i l * c l j) =
                   (if i = j then &1 else &0))
        ==> ?pl pr ml mr.
              !i j a b.
                i IN tr_shared_spectral_books_fermion_label h /\
                j IN tr_shared_spectral_books_fermion_label h /\
                a IN tr_shared_spectral_books_fermion_states (&e) /\
                b IN tr_shared_spectral_books_fermion_states (&e)
                ==> tr_shared_spectral_books_fermion_factors_entry
                      (tr_shared_spectral_books_fermion_channel h
                         (tr_shared_spectral_books_fermion_states
                            (&e + &h + &2 * s)))
                      (tr_shared_spectral_books_fermion_channel h
                         (tr_shared_spectral_books_fermion_states
                            (&e + &h - &2 * s)))
                      pl pr ml mr i j a b =
                    (if i = j /\ a = b then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `spl = \(l:num->bool) (a:num->bool) (k:(num#num)#num#(num->bool)).
          if CARD l = FST(FST k)
          then tr_shared_spectral_books_fermion_multiplier
                 (tr_shared_spectral_books_fermion_order
                    (tr_shared_spectral_books_fermion_weight l) (SND(FST k)))
                 (FST(SND k)) *
               (y:(num->bool)->int->(num->bool)->(num->bool)->int) l
                 (--s - &1 - &(tr_shared_spectral_books_fermion_order
                                 (tr_shared_spectral_books_fermion_weight l)
                                 (SND(FST k))) + &(FST(SND k)))
                 a (SND(SND k))
          else &0` THEN
  ABBREV_TAC
   `spr = \(j:num->bool) (b:num->bool) (k:(num#num)#num#(num->bool)).
          if FST(FST k) = CARD j /\
             SND(FST k) = tr_shared_spectral_books_fermion_weight j
          then (y:(num->bool)->int->(num->bool)->(num->bool)->int) j
                 (s - &(FST(SND k))) (SND(SND k)) b
          else &0` THEN
  ABBREV_TAC
   `sml = \(l:num->bool) (b:num->bool) (k:(num#num)#num#(num->bool)).
          if CARD l = FST(FST k)
          then --(tr_shared_spectral_books_fermion_multiplier
                    (tr_shared_spectral_books_fermion_order
                       (tr_shared_spectral_books_fermion_weight l) (SND(FST k)))
                    (FST(SND k))) *
               (--(&1)) pow (CARD l * FST(FST k)) *
               (y:(num->bool)->int->(num->bool)->(num->bool)->int) l
                 (--s - &1 - &(tr_shared_spectral_books_fermion_order
                                 (tr_shared_spectral_books_fermion_weight l)
                                 (SND(FST k))) + &(FST(SND k)))
                 (SND(SND k)) b
          else &0` THEN
  ABBREV_TAC
   `smr = \(j:num->bool) (a:num->bool) (k:(num#num)#num#(num->bool)).
          if FST(FST k) = CARD j /\
             SND(FST k) = tr_shared_spectral_books_fermion_weight j
          then (y:(num->bool)->int->(num->bool)->(num->bool)->int) j
                 (s - &(FST(SND k))) a (SND(SND k))
          else &0` THEN
  MAP_EVERY EXISTS_TAC
   [`\(i:num->bool) (a:num->bool) (k:(num#num)#num#(num->bool)).
       isum (tr_shared_spectral_books_fermion_label h)
            (\l. bm i l * (spl:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int) l a k)`;
    `spr:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int`;
    `\(i:num->bool) (b:num->bool) (k:(num#num)#num#(num->bool)).
       isum (tr_shared_spectral_books_fermion_label h)
            (\l. bm i l * (sml:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int) l b k)`;
    `smr:(num->bool)->(num->bool)->(num#num)#num#(num->bool)->int`] THEN
  MAP_EVERY X_GEN_TAC [`i:num->bool`; `j:num->bool`; `a:num->bool`; `b:num->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_factors_entry] THEN
  SIMP_TAC[GSYM ISUM_RMUL; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CARD_CHANNEL;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_STATES;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_SWAP_ADD] THEN
  REWRITE_TAC[ISUM_LMUL; GSYM INT_ADD_LDISTRIB] THEN
  TRANS_TAC EQ_TRANS
   `isum (tr_shared_spectral_books_fermion_label h)
     (\l. (bm:(num->bool)->(num->bool)->int) i l *
          ((c:(num->bool)->(num->bool)->int) l j *
           (if a:num->bool = b then &1 else &0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `l:num->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_SPLIT_ENTRY THEN
    EXISTS_TAC `y:(num->bool)->int->(num->bool)->(num->bool)->int` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["spl"; "spr"; "sml"; "smr"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_ASSOC] THEN
  SIMP_TAC[ISUM_RMUL] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Minors on increasing lists of occupied modes; the Pascal minors and the   *)
(* fermion pairing.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_order_emb = new_definition
 `tr_shared_spectral_books_fermion_order_emb (s:num->bool) =
        @e:num->num. (!i. i < CARD s ==> e i IN s) /\
                     (!i j. i < j /\ j < CARD s ==> e i < e j)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_INCREASING_ENUM_EXISTS = prove
 (`!n (s:num->bool).
        s HAS_SIZE n
        ==> ?e. (!i. i < n ==> e i IN s) /\
                (!i j. i < j /\ j < n ==> e i < e j)`,
  INDUCT_TAC THENL [MESON_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `s:num->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:num. a IN s /\ !x. x IN s ==> a <= x` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `\x:num. x IN s` num_WOP) THEN ASM_SMT_TAC[MEMBER_NOT_EMPTY; HAS_SIZE;
     CARD_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s DELETE (a:num)`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE];
    DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\i. if i = 0 then a else (e:num->num)(i - 1)` THEN
  ASM_SMT_TAC[]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB = prove
 (`!s:num->bool.
        FINITE s
        ==> (!i. i < CARD s
                 ==> tr_shared_spectral_books_fermion_order_emb s i IN s) /\
            (!i j. i < j /\ j < CARD s
                   ==> tr_shared_spectral_books_fermion_order_emb s i <
                       tr_shared_spectral_books_fermion_order_emb s j) /\
            IMAGE (tr_shared_spectral_books_fermion_order_emb s)
                  {i:num | i < CARD s} = s`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. i < CARD s ==> tr_shared_spectral_books_fermion_order_emb s i IN s) /\
    (!i j. i < j /\ j < CARD s
           ==> tr_shared_spectral_books_fermion_order_emb s i <
               tr_shared_spectral_books_fermion_order_emb s j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_fermion_order_emb;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_INCREASING_ENUM_EXISTS; HAS_SIZE];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let tr_shared_spectral_books_fermion_sort = new_definition
 `tr_shared_spectral_books_fermion_sort (s:num->bool) =
        list_of_seq (tr_shared_spectral_books_fermion_order_emb s) (CARD s)`;;

let tr_shared_spectral_books_fermion_state_minor = new_definition
 `tr_shared_spectral_books_fermion_state_minor
     (f:num->num->int) (s:num->bool) (t:num->bool) =
  if CARD t = CARD s
  then ring_det integer_ring {i:num | i < CARD s}
         (\i j. f (tr_shared_spectral_books_fermion_order_emb s i)
                  (tr_shared_spectral_books_fermion_order_emb t j))
  else &0`;;

let tr_shared_spectral_books_fermion_pascal_minor = new_definition
 `tr_shared_spectral_books_fermion_pascal_minor =
        tr_shared_spectral_books_fermion_state_minor
          (\i j. &(binom(i,j)))`;;

let tr_shared_spectral_books_fermion_pairing_sign = new_definition
 `tr_shared_spectral_books_fermion_pairing_sign (s:num->bool) =
        (--(&1):int) pow (binom(CARD s,2) + nsum s (\i. i))`;;

let tr_shared_spectral_books_fermion_pairing = new_definition
 `tr_shared_spectral_books_fermion_pairing (s:num->bool) (t:num->bool) =
        tr_shared_spectral_books_fermion_pairing_sign s *
        tr_shared_spectral_books_fermion_state_minor
          (\i j. &(binom(i + j,i))) s t`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_EQ_ZERO_OF_CARD_NE = prove
 (`!(s:num->bool) (t:num->bool).
        ~(CARD s = CARD t) ==> tr_shared_spectral_books_fermion_pairing s t = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pairing;
              tr_shared_spectral_books_fermion_state_minor] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[INT_MUL_RZERO]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NSUM_SPLIT_SUC = prove
 (`!f q. nsum(0..SUC q) f = f 0 + nsum(0..q) (\j. f(SUC j))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP NSUM_CLAUSES_LEFT (ARITH_RULE `0 <= SUC q`)] THEN
  REWRITE_TAC[ARITH_RULE `0 + 1 = (1:num)`] THEN AP_TERM_TAC THEN
  SUBST1_TAC(ARITH_RULE `(1:num) = 0 + 1`) THEN
  SUBST1_TAC(ARITH_RULE `SUC q = q + 1`) THEN
  REWRITE_TAC[NSUM_OFFSET; ADD1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_VANDERMONDE = prove
 (`!m n p. nsum (0..p) (\k. binom(m,k) * binom(n,p - k)) = binom(m + n,p)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `!k. binom(0,k) * binom(n,p - k) =
                      if k = 0 then binom(n,p) else 0` (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN REWRITE_TAC[binom; SUB_0; MULT_CLAUSES; NOT_SUC];
      REWRITE_TAC[NSUM_DELTA; IN_NUMSEG; LE_0; ADD_CLAUSES]];
    ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; NSUM_SING; binom; SUB_0; MULT_CLAUSES]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL [`n:num`; `SUC p`] th) THEN
                        MP_TAC(SPECL [`n:num`; `p:num`] th)) THEN
  REWRITE_TAC[ARITH_RULE `SUC m + n = SUC(m + n)`; binom] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_NSUM_SPLIT_SUC; binom; SUB_0;
              SUB_SUC; MULT_CLAUSES; RIGHT_ADD_DISTRIB; NSUM_ADD_NUMSEG] THEN
  ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_OF_NUM = prove
 (`!(s:A->bool) f. FINITE s ==> isum s (\x. &(f x)) = &(nsum s f):int`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SPEC_TAC(`s:A->bool`, `s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[ISUM_CLAUSES; NSUM_CLAUSES; GSYM INT_OF_NUM_ADD]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_GRAM_ENTRY = prove
 (`!N i j. i < N
           ==> isum {k:num | k < N} (\k. &(binom(i,k)) * &(binom(j,k))) =
               &(binom(i + j,i)):int`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_OF_NUM_MUL] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_OF_NUM; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN
   `nsum {k:num | k < N} (\k. binom(i,k) * binom(j,k)) =
    nsum (0..i) (\k. binom(i,k) * binom(j,k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BINOM_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_VANDERMONDE; NSUM_EQ; IN_NUMSEG; BINOM_SYM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_RESTRICT_CONJ = prove
 (`!(P:A->bool) Q f. isum {x | P x /\ Q x} f = isum {x | P x} (\x. if Q x then f x else &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET; IN_ELIM_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_GRAM_MINOR = prove
 (`!N (s:num->bool) (t:num->bool).
        FINITE s /\ FINITE t /\ s SUBSET {r:num | r < N}
        ==> tr_shared_spectral_books_fermion_state_minor
              (\i j. &(binom(i + j,i))) s t =
            isum {u:num->bool | u SUBSET {r:num | r < N}}
              (\u. tr_shared_spectral_books_fermion_pascal_minor s u *
                   tr_shared_spectral_books_fermion_pascal_minor t u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pascal_minor;
              tr_shared_spectral_books_fermion_state_minor] THEN
  ASM_CASES_TAC `CARD(t:num->bool) = CARD(s:num->bool)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_SMT_TAC[ISUM_EQ_0]] THEN
  ABBREV_TAC `n = CARD(s:num->bool)` THEN
  ABBREV_TAC `es = tr_shared_spectral_books_fermion_order_emb s` THEN
  ABBREV_TAC `et = tr_shared_spectral_books_fermion_order_emb t` THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  MP_TAC(SPEC `t:num->bool` TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_det integer_ring {i:num | i < n}
      (\i j. &(binom((es:num->num) i + (et:num->num) j,es i))) =
    ring_det integer_ring {i:num | i < n}
      (\i j. ring_sum integer_ring {k:num | k < N}
               (\k. ring_mul integer_ring (&(binom(es i,k))) (&(binom(et j,k)))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_RING_SUM; INTEGER_RING] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_GRAM_ENTRY THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `{i:num | i < n}`; `{k:num | k < N}`;
                 `\i k. &(binom((es:num->num) i,k)):int`;
                 `\k j. &(binom((et:num->num) j,k)):int`]
    TR_CAUCHY_BINET_DET_MUL_EQ_SUM_PRINCIPAL_MINORS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_RING; IN_UNIV; CARD_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM INTEGER_RING; INTEGER_RING_SUM] THEN
  REWRITE_TAC[INTEGER_RING] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_RESTRICT_CONJ] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `u:num->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(u:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_MUL_LZERO] THEN
  ABBREV_TAC `eu = tr_shared_spectral_books_fermion_order_emb u` THEN
  MP_TAC(SPEC `u:num->bool` TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `eu:num->num`; `{i:num | i < n}`;
                 `\x y:num. isum {i:num | i < n}
                     (\i. &(binom((et:num->num) i,x)) * &(binom((es:num->num) i,y)))`]
    RING_DET_REINDEX) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `{i:num | i < n}`;
                 `\i k. &(binom((et:num->num) k,(eu:num->num) i)):int`;
                 `\k j. &(binom((es:num->num) k,(eu:num->num) j)):int`]
    RING_DET_MUL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_RING; IN_UNIV; INTEGER_RING_SUM] THEN
  ASM_SMT_TAC[RING_DET_TRANSP; FINITE_NUMSEG_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_MINOR_SELF = prove
 (`!s:num->bool. FINITE s ==> tr_shared_spectral_books_fermion_pascal_minor s s = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pascal_minor;
              tr_shared_spectral_books_fermion_state_minor] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DET_LOWERTRIANGULAR; FINITE_NUMSEG_LT; IN_ELIM_THM; INTEGER_RING;
               BINOM_LT] THEN
  REWRITE_TAC[BINOM_REFL; INTEGER_RING_PRODUCT; IPRODUCT_ONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_ENUM = prove
 (`!s:num->bool.
        FINITE s
        ==> tr_shared_spectral_books_fermion_weight s =
            nsum {i | i < CARD s}
              (\i. 2 * tr_shared_spectral_books_fermion_order_emb s i + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_weight] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM(ASSUME
   `IMAGE (tr_shared_spectral_books_fermion_order_emb s) {i:num | i < CARD s} = s`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_NE_0 = prove
 (`!(s:A->bool) (f:A->int). ~(isum s f = &0) ==> ?r. r IN s /\ ~(f r = &0)`,
  MESON_TAC[ISUM_EQ_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EQ_OR_WEIGHT_LT_OF_PASCAL_MINOR_NE_ZERO = prove
 (`!(s:num->bool) (t:num->bool).
        FINITE s /\ FINITE t /\
        ~(tr_shared_spectral_books_fermion_pascal_minor s t = &0)
        ==> s = t \/
            tr_shared_spectral_books_fermion_weight t <
            tr_shared_spectral_books_fermion_weight s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pascal_minor;
              tr_shared_spectral_books_fermion_state_minor] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `n = CARD(s:num->bool)` THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  MP_TAC(SPEC `t:num->bool` TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `es = tr_shared_spectral_books_fermion_order_emb s` THEN
  ABBREV_TAC `et = tr_shared_spectral_books_fermion_order_emb t` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[ring_det; INTEGER_RING_SUM; INTEGER_RING_PRODUCT; INTEGER_RING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_NE_0) THEN
  REWRITE_TAC[IN_ELIM_THM; INT_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->num` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_sign]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> try fst(dest_const(fst(strip_comb t))) = "iproduct"
                             with Failure _ -> false)) (concl th))) THEN
  SIMP_TAC[IPRODUCT_EQ_0; FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_EXISTS_THM;
           INT_OF_NUM_EQ; BINOM_EQ_0] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_ENUM] THEN
  MP_TAC(ISPECL [`\i:num. 2 * (et:num->num) i + 1`; `p:num->num`; `{i:num | i < n}`]
    NSUM_PERMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  ASM_CASES_TAC `!i. i < n ==> (et:num->num)(p i) = (es:num->num) i` THENL
   [ASM_SMT_TAC[PERMUTES_IMAGE; IMAGE_o; IMAGE_EQ; o_THM];
    DISJ2_TAC THEN MATCH_MP_TAC NSUM_LT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_DET_WEIGHT_TRIANGULAR = prove
 (`!(s:A->bool) (w:A->num) (f:A->A->int).
        FINITE s /\
        (!i j. i IN s /\ j IN s /\ ~(f i j = &0) ==> i = j \/ w j < w i)
        ==> ring_det integer_ring s f = iproduct s (\i. f i i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_det; INTEGER_RING_SUM; INTEGER_RING_PRODUCT] THEN
  TRANS_TAC EQ_TRANS
   `isum {p | p permutes s}
      (\p. if p = I then iproduct s (\i. (f:A->A->int) i i) else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `p:A->A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SIGN_I; I_THM] THENL
     [REWRITE_TAC[INTEGER_RING; INT_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `?i:A. i IN s /\ (f:A->A->int) i (p i) = &0` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM] THEN
      X_GEN_TAC `k:A` THEN ASM_CASES_TAC `(p:A->A) k = k` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(k:A) IN s` ASSUME_TAC THENL
       [ASM_SMT_TAC[permutes];
        ALL_TAC] THEN
      SUBGOAL_THEN `!i:A. i IN s ==> (p:A->A) i = i \/ (w:A->num)(p i) < w i`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[PERMUTES_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN `nsum s ((w:A->num) o (p:A->A)) < nsum s w` MP_TAC THENL
       [MATCH_MP_TAC NSUM_LT THEN ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[];
          EXISTS_TAC `k:A` THEN
          ASM_SMT_TAC[]];
        ASM_SMT_TAC[NSUM_PERMUTE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `iproduct s (\i. (f:A->A->int) i (p i)) = &0` SUBST1_TAC THENL
     [ASM_SIMP_TAC[IPRODUCT_EQ_0] THEN EXISTS_TAC `i:A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTEGER_RING; INT_MUL_RZERO]];
    REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM; PERMUTES_I]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_SUBSET_LT = prove
 (`!(h:num) (s:num->bool).
        s IN tr_shared_spectral_books_fermion_label h ==> s SUBSET {r:num | r < h}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE) THEN
  STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `r:num` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`s:num->bool`; `r:num`] TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LT_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `tr_shared_spectral_books_fermion_weight s <= h` THEN
  ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_OF_PASCAL_MINOR_NE_ZERO = prove
 (`!(h:num) (s:num->bool) (u:num->bool).
        s IN tr_shared_spectral_books_fermion_label h /\ FINITE u /\
        ~(tr_shared_spectral_books_fermion_pascal_minor s u = &0)
        ==> u IN tr_shared_spectral_books_fermion_label h`,
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_EQ_OR_WEIGHT_LT_OF_PASCAL_MINOR_NE_ZERO;
    tr_shared_spectral_books_fermion_pascal_minor; tr_shared_spectral_books_fermion_state_minor;
    CARD_EQ_0; tr_shared_spectral_books_fermion_label;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_GRAM_LABEL = prove
 (`!(h:num) (s:num->bool) (t:num->bool).
        s IN tr_shared_spectral_books_fermion_label h /\
        t IN tr_shared_spectral_books_fermion_label h
        ==> tr_shared_spectral_books_fermion_pairing s t =
            tr_shared_spectral_books_fermion_pairing_sign s *
            isum (tr_shared_spectral_books_fermion_label h)
              (\u. tr_shared_spectral_books_fermion_pascal_minor s u *
                   tr_shared_spectral_books_fermion_pascal_minor t u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pairing] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`h:num`; `s:num->bool`; `t:num->bool`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_GRAM_MINOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_SUBSET_LT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_SUBSET_LT];
    X_GEN_TAC `u:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[INT_ENTIRE] THEN DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_OF_PASCAL_MINOR_NE_ZERO THEN
    EXISTS_TAC `s:num->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{r:num | r < h}` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_SIGN_ABS = prove
 (`!s:num->bool. abs(tr_shared_spectral_books_fermion_pairing_sign s) = &1`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_pairing_sign; INT_ABS_POW;
              INT_ABS_NEG; INT_ABS_NUM; INT_POW_ONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_MINOR_DET_LABEL = prove
 (`!h:num. ring_det integer_ring (tr_shared_spectral_books_fermion_label h)
             tr_shared_spectral_books_fermion_pascal_minor = &1`,
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_DET_WEIGHT_TRIANGULAR;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_EQ_OR_WEIGHT_LT_OF_PASCAL_MINOR_NE_ZERO;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE; IPRODUCT_EQ;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_MINOR_SELF; IPRODUCT_ONE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_LEFT_INVERSE = prove
 (`!h:num.
        ?bm:(num->bool)->(num->bool)->int.
          !i j. i IN tr_shared_spectral_books_fermion_label h /\
                j IN tr_shared_spectral_books_fermion_label h
                ==> isum (tr_shared_spectral_books_fermion_label h)
                      (\l. bm i l * tr_shared_spectral_books_fermion_pairing l j) =
                    (if i = j then &1 else &0)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `tr_shared_spectral_books_fermion_label h`;
                 `tr_shared_spectral_books_fermion_pairing`]
    RING_DET_UNIT_INVERSE) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_SUM; INTEGER_RING_UNIT;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  SUBGOAL_THEN
   `ring_det integer_ring (tr_shared_spectral_books_fermion_label h)
      tr_shared_spectral_books_fermion_pairing =
    ring_det integer_ring (tr_shared_spectral_books_fermion_label h)
       (\i j. isum (tr_shared_spectral_books_fermion_label h)
          (\k. (tr_shared_spectral_books_fermion_pairing_sign i *
                tr_shared_spectral_books_fermion_pascal_minor i k) *
               tr_shared_spectral_books_fermion_pascal_minor j k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN
    MAP_EVERY X_GEN_TAC [`i:num->bool`; `j:num->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_GRAM_LABEL] THEN
    REWRITE_TAC[GSYM ISUM_LMUL; INT_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `tr_shared_spectral_books_fermion_label h`;
                 `\i k. tr_shared_spectral_books_fermion_pairing_sign i *
                        tr_shared_spectral_books_fermion_pascal_minor i k`;
                 `\k j. tr_shared_spectral_books_fermion_pascal_minor j k`]
    RING_DET_MUL) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_SUM;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `tr_shared_spectral_books_fermion_label h`;
                 `tr_shared_spectral_books_fermion_pairing_sign`;
                 `tr_shared_spectral_books_fermion_pascal_minor`]
    RING_DET_ROWS_MUL) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_PRODUCT;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_DET_TRANSP; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_PASCAL_MINOR_DET_LABEL; INT_MUL_RID] THEN
  MATCH_MP_TAC(INT_ARITH `abs(x:int) = &1 ==> x = &1 \/ x = -- &1`) THEN
  SIMP_TAC[GSYM IPRODUCT_ABS; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_LABEL;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_PAIRING_SIGN_ABS; IPRODUCT_ONE]);;

(* ------------------------------------------------------------------------- *)
(* Integer matrix elements of normal-ordered fields.                         *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_wedge_sign = new_definition
 `tr_shared_spectral_books_fermion_wedge_sign (r:num) (s:num->bool) =
        (--(&1):int) pow CARD {x:num | x IN s /\ x < r}`;;

let tr_shared_spectral_books_fermion_negative_choose = new_definition
 `tr_shared_spectral_books_fermion_negative_choose (r:num) (j:num) =
        (--(&1):int) pow j * &(binom(r + j,j))`;;

let tr_shared_spectral_books_fermion_list_mode = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_list_mode [] (b:int) (x:num->bool) (y:num->bool) =
     if b = &0 /\ x = y then &1 else &0) /\
  (tr_shared_spectral_books_fermion_list_mode (CONS (j:num) l) b x y =
     isum x (\r. &(binom(r,j)) * tr_shared_spectral_books_fermion_wedge_sign r x *
                 tr_shared_spectral_books_fermion_list_mode l (b - &r + &j)
                   (x DELETE r) y) +
     (--(&1):int) pow (LENGTH l) *
     isum y (\r. tr_shared_spectral_books_fermion_negative_choose r j *
                 tr_shared_spectral_books_fermion_wedge_sign r y *
                 tr_shared_spectral_books_fermion_list_mode l (b + &r + &1 + &j)
                   x (y DELETE r)))`;;

let tr_shared_spectral_books_fermion_block_mode = new_definition
 `tr_shared_spectral_books_fermion_block_mode (s:num->bool) =
        tr_shared_spectral_books_fermion_list_mode
          (tr_shared_spectral_books_fermion_sort s)`;;

let tr_shared_spectral_books_fermion_list_weight = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_list_weight [] = 0) /\
  (tr_shared_spectral_books_fermion_list_weight (CONS (r:num) l) =
     (2 * r + 1) + tr_shared_spectral_books_fermion_list_weight l)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_DELETE = prove
 (`!(s:num->bool) r.
        FINITE s /\ r IN s
        ==> &(tr_shared_spectral_books_fermion_weight s):int =
            &(tr_shared_spectral_books_fermion_weight (s DELETE r)) + &2 * &r + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_weight] THEN
  MP_TAC(ISPECL [`\i:num. 2 * i + 1`; `s:num->bool`; `r:num`] NSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_LIST_MODE_NE_ZERO = prove
 (`!(l:num list) (b:int) (x:num->bool) (y:num->bool).
        FINITE x /\ FINITE y /\
        ~(tr_shared_spectral_books_fermion_list_mode l b x y = &0)
        ==> &(tr_shared_spectral_books_fermion_weight x):int =
            &(tr_shared_spectral_books_fermion_weight y) + &2 * b +
            &(tr_shared_spectral_books_fermion_list_weight l)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_list_mode;
              tr_shared_spectral_books_fermion_list_weight] THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_NE_0;
    FINITE_DELETE; TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_DELETE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_APPEND = prove
 (`!l l'. tr_shared_spectral_books_fermion_list_weight (APPEND l l') =
          tr_shared_spectral_books_fermion_list_weight l +
          tr_shared_spectral_books_fermion_list_weight l'`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; tr_shared_spectral_books_fermion_list_weight] THEN
  ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_LIST_OF_SEQ = prove
 (`!(f:num->num) n.
        tr_shared_spectral_books_fermion_list_weight (list_of_seq f n) =
        nsum {i | i < n} (\i. 2 * f i + 1)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; tr_shared_spectral_books_fermion_list_weight;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_APPEND] THEN
  REWRITE_TAC[LT; NSUM_CLAUSES; EMPTY_GSPEC] THEN
  REWRITE_TAC[SET_RULE `{i:num | i = n \/ i < n} = n INSERT {i | i < n}`] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_SORT = prove
 (`!s:num->bool.
        FINITE s
        ==> tr_shared_spectral_books_fermion_list_weight
              (tr_shared_spectral_books_fermion_sort s) =
            tr_shared_spectral_books_fermion_weight s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_sort;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_LIST_OF_SEQ;
              tr_shared_spectral_books_fermion_weight] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM(ASSUME
   `IMAGE (tr_shared_spectral_books_fermion_order_emb s) {i:num | i < CARD s} = s`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_BLOCK_MODE_NE_ZERO = prove
 (`!(s:num->bool) (b:int) (x:num->bool) (y:num->bool).
        FINITE s /\ FINITE x /\ FINITE y /\
        ~(tr_shared_spectral_books_fermion_block_mode s b x y = &0)
        ==> &(tr_shared_spectral_books_fermion_weight x):int =
            &(tr_shared_spectral_books_fermion_weight y) + &2 * b +
            &(tr_shared_spectral_books_fermion_weight s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_SORT
    (ASSUME `FINITE(s:num->bool)`)) THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_LIST_MODE_NE_ZERO;
    tr_shared_spectral_books_fermion_block_mode]);;

(* ------------------------------------------------------------------------- *)
(* Finite truncations of the coefficient identity, energy conservation.      *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_truncated_rhs = new_definition
 `tr_shared_spectral_books_fermion_truncated_rhs
     (i:num->bool) (j:num->bool) (x:num->bool) (y:num->bool) (s:int) (n:num) =
  let l = tr_shared_spectral_books_fermion_order
            (tr_shared_spectral_books_fermion_weight i)
            (tr_shared_spectral_books_fermion_weight j) in
  isum (0..l)
    (\a. tr_shared_spectral_books_fermion_multiplier l a *
         (isum {k:num->bool | k SUBSET {r:num | r < n}}
            (\k. tr_shared_spectral_books_fermion_block_mode i
                   (--s - &1 - &l + &a) x k *
                 tr_shared_spectral_books_fermion_block_mode j (s - &a) k y) -
          (--(&1):int) pow (CARD i * CARD j) *
          isum {k:num->bool | k SUBSET {r:num | r < n}}
            (\k. tr_shared_spectral_books_fermion_block_mode j (s - &a) x k *
                 tr_shared_spectral_books_fermion_block_mode i
                   (--s - &1 - &l + &a) k y)))`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_SUBSET = prove
 (`!(b:int) n. b <= &n
        ==> tr_shared_spectral_books_fermion_states b SUBSET
            {k:num->bool | k SUBSET {r:num | r < n}}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES; IN_ELIM_THM] THEN
  X_GEN_TAC `k:num->bool` THEN STRIP_TAC THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num->bool`; `r:num`] TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LT_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tr_shared_spectral_books_fermion_weight k <= n` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_EQ_0 = prove
 (`!l a. l < a ==> tr_shared_spectral_books_fermion_multiplier l a = &0`,
  SIMP_TAC[tr_shared_spectral_books_fermion_multiplier; BINOM_LT; INT_MUL_RZERO]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_ALT = prove
 (`!s:num->bool.
        FINITE s
        ==> tr_shared_spectral_books_fermion_weight s =
            2 * nsum s (\i. i) + CARD s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_weight] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_LMUL; CARD_EQ_NSUM]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_TWO_MUL_ORDER_ADD = prove
 (`!(i:num->bool) (j:num->bool).
        FINITE i /\ FINITE j /\ ~(i = {}) /\ CARD i = CARD j
        ==> &2 * &(tr_shared_spectral_books_fermion_order
                     (tr_shared_spectral_books_fermion_weight i)
                     (tr_shared_spectral_books_fermion_weight j)) + &2:int =
            &(tr_shared_spectral_books_fermion_weight i) +
            &(tr_shared_spectral_books_fermion_weight j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_ALT;
               tr_shared_spectral_books_fermion_order] THEN
  SUBGOAL_THEN `1 <= CARD(j:num->bool)` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  SPEC_TAC(`nsum (i:num->bool) (\i. i)`, `p:num`) THEN
  SPEC_TAC(`nsum (j:num->bool) (\i. i)`, `q:num`) THEN
  SPEC_TAC(`CARD(j:num->bool)`, `c:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `((2 * p + c) + 2 * q + c) DIV 2 = p + q + c` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  ASM_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_RHS_EQ_ZERO_OF_WEIGHT_NE = prove
 (`!(i:num->bool) (j:num->bool) (x:num->bool) (y:num->bool) (s:int) (n:num).
        FINITE i /\ FINITE j /\ FINITE x /\ FINITE y /\
        ~(i = {}) /\ CARD i = CARD j /\
        ~(tr_shared_spectral_books_fermion_weight x =
          tr_shared_spectral_books_fermion_weight y)
        ==> tr_shared_spectral_books_fermion_truncated_rhs i j x y s n = &0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_truncated_rhs] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_TWO_MUL_ORDER_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = tr_shared_spectral_books_fermion_order
                    (tr_shared_spectral_books_fermion_weight i)
                    (tr_shared_spectral_books_fermion_weight j)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!(u:num->bool) (v:num->bool) b1 b2.
      (u = i /\ v = j \/ u = j /\ v = i) /\ b1 + b2 = --(&1) - &l
      ==> isum {k:num->bool | k SUBSET {r:num | r < n}}
            (\k. tr_shared_spectral_books_fermion_block_mode u b1 x k *
                 tr_shared_spectral_books_fermion_block_mode v b2 k y) = &0`
  (fun th -> MP_TAC(SPECL [`i:num->bool`; `j:num->bool`;
                          `--s - &1 - &l + &a:int`; `s - &a:int`] th) THEN
             MP_TAC(SPECL [`j:num->bool`; `i:num->bool`;
                          `s - &a:int`; `--s - &1 - &l + &a:int`] th)) THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN
     `FINITE(u:num->bool) /\ FINITE(v:num->bool) /\
      &(tr_shared_spectral_books_fermion_weight u) +
      &(tr_shared_spectral_books_fermion_weight v):int =
      &(tr_shared_spectral_books_fermion_weight i) +
      &(tr_shared_spectral_books_fermion_weight j)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `k:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(k:num->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_BLOCK_MODE_NE_ZERO];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Laurent polynomials over the integers: coefficient sequences of finite    *)
(* support with the convolution product.                                     *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_laurent_ring = new_definition
 `tr_shared_spectral_books_laurent_ring =
        ring({p:int->int | FINITE {n:int | ~(p n = &0)}},
             (\n:int. &0:int),
             (\n:int. if n = &0 then &1 else &0:int),
             (\(p:int->int) (n:int). --(p n)),
             (\(p:int->int) (q:int->int) (n:int). p n + q n),
             (\(p:int->int) (q:int->int) (n:int).
                 isum {k:int | ~(p k = &0)} (\k. p k * q(n - k))))`;;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPERSET = prove
 (`!(p:int->int) (q:int->int) n a.
        {k | ~(p k = &0)} SUBSET a
        ==> isum {k | ~(p k = &0)} (\k. p k * q(n - k)) =
            isum a (\k. p k * q(n - k))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[INT_MUL_LZERO]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPPORT = prove
 (`!(p:int->int) (q:int->int).
        FINITE {k | ~(p k = &0)} /\ FINITE {k | ~(q k = &0)}
        ==> {n | ~(isum {k | ~(p k = &0)} (\k. p k * q(n - k)) = &0)} SUBSET
            IMAGE (\(k,j). k + j) ({k | ~(p k = &0)} CROSS {k | ~(q k = &0)})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `n:int` THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_NE_0) THEN
  REWRITE_TAC[IN_ELIM_THM; INT_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n - k:int`] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_FINITE = prove
 (`!(p:int->int) (q:int->int).
        FINITE {k | ~(p k = &0)} /\ FINITE {k | ~(q k = &0)}
        ==> FINITE {n | ~(isum {k | ~(p k = &0)} (\k. p k * q(n - k)) = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\(k,j). k + j)
                ({k:int | ~(p k = &0)} CROSS {k:int | ~(q k = &0)})` THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPPORT; FINITE_IMAGE;
               FINITE_CROSS]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SYM = prove
 (`!(p:int->int) (q:int->int) n.
        FINITE {k | ~(p k = &0)} /\ FINITE {k | ~(q k = &0)}
        ==> isum {k | ~(p k = &0)} (\k. p k * q(n - k)) =
            isum {k | ~(q k = &0)} (\k. q k * p(n - k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = {k:int | ~(p k = &0)} UNION
                  IMAGE (\j. n - j) {k:int | ~(q k = &0)}` THEN
  SUBGOAL_THEN `FINITE(c:int->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:int->int`; `q:int->int`; `n:int`; `c:int->bool`]
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPERSET) THEN
  ANTS_TAC THENL [EXPAND_TAC "c" THEN SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`q:int->int`; `p:int->int`; `n:int`;
                 `IMAGE (\k:int. n - k) c`]
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPERSET) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; IN_UNION] THEN
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN EXISTS_TAC `n - j:int` THEN
    CONJ_TAC THENL [INT_ARITH_TAC; DISJ2_TAC] THEN
    EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ISUM_IMAGE; ISUM_EQ; o_THM]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_ASSOC = prove
 (`!(p:int->int) (q:int->int) (r:int->int) n.
        FINITE {k | ~(p k = &0)} /\ FINITE {k | ~(q k = &0)} /\
        FINITE {k | ~(r k = &0)}
        ==> isum {k | ~(p k = &0)}
              (\k. p k * isum {j | ~(q j = &0)} (\j. q j * r((n - k) - j))) =
            isum {m | ~(isum {k | ~(p k = &0)} (\k. p k * q(m - k)) = &0)}
              (\m. isum {k | ~(p k = &0)} (\k. p k * q(m - k)) * r(n - m))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `mm = IMAGE (\(k,j). k + j)
                     ({k:int | ~(p k = &0)} CROSS {k:int | ~(q k = &0)})` THEN
  SUBGOAL_THEN `FINITE(mm:int->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `isum {m | ~(isum {k | ~(p k = &0)} (\k. p k * q(m - k)) = &0)}
        (\m. isum {k | ~(p k = &0)} (\k. p k * q(m - k)) * r(n - m)) =
    isum mm (\m. isum {k | ~(p k = &0)} (\k. p k * q(m - k)) * r(n - m))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPPORT];
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[INT_MUL_LZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ISUM_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `k:int` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_MUL_ASSOC; ISUM_LMUL] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `isum mm (\m. q(m - k) * r(n - m)) =
    isum (IMAGE (\j. k + j) {j:int | ~(q j = &0)}) (\m. q(m - k) * r(n - m))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "mm" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; EXISTS_PAIR_THM;
                  IN_CROSS; IN_ELIM_THM] THEN
      X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`k:int`; `j:int`] THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[IN_IMAGE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ISUM_IMAGE; ISUM_EQ; o_THM]);;


let TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING = prove
 (`ring_carrier tr_shared_spectral_books_laurent_ring =
     {p:int->int | FINITE {n:int | ~(p n = &0)}} /\
   ring_0 tr_shared_spectral_books_laurent_ring = (\n:int. &0:int) /\
   ring_1 tr_shared_spectral_books_laurent_ring =
     (\n:int. if n = &0 then &1 else &0:int) /\
   ring_neg tr_shared_spectral_books_laurent_ring =
     (\(p:int->int) (n:int). --(p n)) /\
   ring_add tr_shared_spectral_books_laurent_ring =
     (\(p:int->int) (q:int->int) (n:int). p n + q n) /\
   ring_mul tr_shared_spectral_books_laurent_ring =
     (\(p:int->int) (q:int->int) (n:int).
         isum {k:int | ~(p k = &0)} (\k. p k * q(n - k)))`,
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[tr_shared_spectral_books_laurent_ring;
                   GSYM(CONJUNCT2 ring_tybij)] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{&0:int}` THEN
    ASM_SMT_TAC[FINITE_SING];
    REWRITE_TAC[INT_NEG_EQ_0];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n:int | ~(x n = &0)} UNION {n | ~(y n = &0)}` THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET; IN_UNION; IN_ELIM_THM] THEN
    INT_ARITH_TAC;
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_FINITE];
    REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC;
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SYM];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_ASSOC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:int` THEN
    SUBGOAL_THEN `{k:int | ~((if k = &0 then &1 else &0) = &0)} = {&0}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[ISUM_SING; INT_SUB_RZERO; INT_MUL_LID]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ASM_SIMP_TAC[GSYM ISUM_ADD; INT_ADD_LDISTRIB]]);;

let tr_shared_spectral_books_laurent_mono = new_definition
 `tr_shared_spectral_books_laurent_mono (c:int) (d:int) =
        \n:int. if n = d then c else &0`;;

let tr_shared_spectral_books_laurent_clear = new_definition
 `tr_shared_spectral_books_laurent_clear (l:num) =
        ring_pow tr_shared_spectral_books_laurent_ring
          (ring_sub tr_shared_spectral_books_laurent_ring
             (ring_1 tr_shared_spectral_books_laurent_ring)
             (tr_shared_spectral_books_laurent_mono (&1) (&1)))
          l`;;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO = prove
 (`!(c:int) (d:int).
        tr_shared_spectral_books_laurent_mono c d IN
        ring_carrier tr_shared_spectral_books_laurent_ring`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; IN_ELIM_THM;
              tr_shared_spectral_books_laurent_mono] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:int}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Laurent polynomial entries of mixed normal products.  The first variable  *)
(* is set to one (side F) and the second is the Laurent indeterminate        *)
(* (side T).                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ZERO = prove
 (`!d:int. tr_shared_spectral_books_laurent_mono (&0) d =
           ring_0 tr_shared_spectral_books_laurent_ring`,
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM;
              tr_shared_spectral_books_laurent_mono; COND_ID]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE = prove
 (`ring_1 tr_shared_spectral_books_laurent_ring =
   tr_shared_spectral_books_laurent_mono (&1) (&0)`,
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM;
              tr_shared_spectral_books_laurent_mono]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL = prove
 (`!(a:int) (b:int) (d:int) (e:int).
        ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_mono a d)
          (tr_shared_spectral_books_laurent_mono b e) =
        tr_shared_spectral_books_laurent_mono (a * b) (d + e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM] THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[tr_shared_spectral_books_laurent_mono] THEN
  ASM_CASES_TAC `a:int = &0` THENL
   [ASM_REWRITE_TAC[COND_ID; EMPTY_GSPEC; ISUM_CLAUSES; INT_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `{k:int | ~((if k = d then a else &0) = &0)} = {d}` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[ISUM_SING]]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ADD = prove
 (`!(a:int) (b:int) (d:int).
        ring_add tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_mono a d)
          (tr_shared_spectral_books_laurent_mono b d) =
        tr_shared_spectral_books_laurent_mono (a + b) d`,
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM;
              tr_shared_spectral_books_laurent_mono] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INT_ADD_RID]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM = prove
 (`!(s:A->bool) (f:A->int->int).
        FINITE s /\
        (!x. x IN s ==> f x IN ring_carrier tr_shared_spectral_books_laurent_ring)
        ==> ring_sum tr_shared_spectral_books_laurent_ring s f =
            \n. isum s (\x. f x n)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; ISUM_CLAUSES; TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING;
           IN_INSERT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_SUM = prove
 (`!(s:A->bool) (f:A->int) (d:int).
        FINITE s
        ==> ring_sum tr_shared_spectral_books_laurent_ring s
              (\r. tr_shared_spectral_books_laurent_mono (f r) d) =
            tr_shared_spectral_books_laurent_mono (isum s f) d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_shared_spectral_books_laurent_mono] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ETA_AX; ISUM_0]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_OF_INT = prove
 (`!c:int. ring_of_int tr_shared_spectral_books_laurent_ring c =
           tr_shared_spectral_books_laurent_mono c (&0)`,
  SUBGOAL_THEN
   `!n. ring_of_num tr_shared_spectral_books_laurent_ring n =
        tr_shared_spectral_books_laurent_mono (&n) (&0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SMT_TAC[ring_of_num; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ZERO;
      TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ADD];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ring_of_int] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~(&0 <= c:int) ==> &0 <= --c`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM;
              tr_shared_spectral_books_laurent_mono] THEN
  GEN_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC);;


let tr_shared_spectral_books_fermion_field_exponent = new_definition
 `tr_shared_spectral_books_fermion_field_exponent (side:bool) (d:int) =
        if side then d else &0`;;

let tr_shared_spectral_books_fermion_creation_coeff = new_definition
 `tr_shared_spectral_books_fermion_creation_coeff (f:bool#num) (r:num) =
        tr_shared_spectral_books_laurent_mono (&(binom(r,SND f)))
          (tr_shared_spectral_books_fermion_field_exponent (FST f)
             (&r - &(SND f)))`;;

let tr_shared_spectral_books_fermion_annihilation_coeff = new_definition
 `tr_shared_spectral_books_fermion_annihilation_coeff (f:bool#num) (r:num) =
        tr_shared_spectral_books_laurent_mono
          (tr_shared_spectral_books_fermion_negative_choose r (SND f))
          (tr_shared_spectral_books_fermion_field_exponent (FST f)
             (--(&r) - &1 - &(SND f)))`;;

let tr_shared_spectral_books_fermion_mixed_normal = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_mixed_normal [] (x:num->bool) (y:num->bool) =
     if x = y then ring_1 tr_shared_spectral_books_laurent_ring
     else ring_0 tr_shared_spectral_books_laurent_ring) /\
  (tr_shared_spectral_books_fermion_mixed_normal (CONS (f:bool#num) l) x y =
     ring_add tr_shared_spectral_books_laurent_ring
       (ring_sum tr_shared_spectral_books_laurent_ring x
          (\r. ring_mul tr_shared_spectral_books_laurent_ring
                 (ring_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_fermion_creation_coeff f r)
                    (tr_shared_spectral_books_laurent_mono
                       (tr_shared_spectral_books_fermion_wedge_sign r x) (&0)))
                 (tr_shared_spectral_books_fermion_mixed_normal l
                    (x DELETE r) y)))
       (ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_mono
             ((--(&1):int) pow LENGTH l) (&0))
          (ring_sum tr_shared_spectral_books_laurent_ring y
             (\r. ring_mul tr_shared_spectral_books_laurent_ring
                    (ring_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_annihilation_coeff f r)
                       (tr_shared_spectral_books_laurent_mono
                          (tr_shared_spectral_books_fermion_wedge_sign r y) (&0)))
                    (tr_shared_spectral_books_fermion_mixed_normal l x
                       (y DELETE r))))))`;;

let tr_shared_spectral_books_fermion_mode_degree = new_definition
 `tr_shared_spectral_books_fermion_mode_degree
     (l:num list) (x:num->bool) (y:num->bool) =
  (&(tr_shared_spectral_books_fermion_weight x) -
   &(tr_shared_spectral_books_fermion_weight y) -
   &(tr_shared_spectral_books_fermion_list_weight l)) div (&2:int)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_OF_LIST_MODE_NE_ZERO = prove
 (`!(l:num list) (x:num->bool) (y:num->bool) (b:int).
        FINITE x /\ FINITE y /\
        ~(tr_shared_spectral_books_fermion_list_mode l b x y = &0)
        ==> tr_shared_spectral_books_fermion_mode_degree l x y = b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_mode_degree] THEN
  MP_TAC(SPECL [`l:num list`; `b:int`; `x:num->bool`; `y:num->bool`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_LIST_MODE_NE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_CREATE = prove
 (`!(l:num list) j (x:num->bool) (y:num->bool) r.
        FINITE x /\ r IN x
        ==> tr_shared_spectral_books_fermion_mode_degree l (x DELETE r) y =
            tr_shared_spectral_books_fermion_mode_degree (CONS j l) x y - &r + &j`,
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_mode_degree;
    tr_shared_spectral_books_fermion_list_weight; TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_DELETE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_ANNIHILATE = prove
 (`!(l:num list) j (x:num->bool) (y:num->bool) r.
        FINITE y /\ r IN y
        ==> tr_shared_spectral_books_fermion_mode_degree l x (y DELETE r) =
            tr_shared_spectral_books_fermion_mode_degree (CONS j l) x y + &r + &1 + &j`,
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_mode_degree;
    tr_shared_spectral_books_fermion_list_weight; TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_DELETE]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_SUM_GEN = prove
 (`!(s:A->bool) (f:A->int->int) (g:A->int) (d:int).
        FINITE s /\
        (!r. r IN s ==> f r = tr_shared_spectral_books_laurent_mono (g r) d)
        ==> ring_sum tr_shared_spectral_books_laurent_ring s f =
            tr_shared_spectral_books_laurent_mono (isum s g) d`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_ONE_VARIABLE = prove
 (`!(side:bool) (l:num list) (x:num->bool) (y:num->bool).
        FINITE x /\ FINITE y
        ==> tr_shared_spectral_books_fermion_mixed_normal
              (MAP (\j. (side,j)) l) x y =
            tr_shared_spectral_books_laurent_mono
              (tr_shared_spectral_books_fermion_list_mode l
                 (tr_shared_spectral_books_fermion_mode_degree l x y) x y)
              (tr_shared_spectral_books_fermion_field_exponent side
                 (tr_shared_spectral_books_fermion_mode_degree l x y))`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_mixed_normal;
                tr_shared_spectral_books_fermion_list_mode] THEN
    ASM_SMT_TAC[tr_shared_spectral_books_fermion_mode_degree;
      tr_shared_spectral_books_fermion_list_weight; INT_SUB_REFL; INT_SUB_RZERO;
      tr_shared_spectral_books_fermion_field_exponent; TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE;
      COND_ID; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ZERO];
    ALL_TAC] THEN

  MAP_EVERY X_GEN_TAC [`x:num->bool`; `y0:num->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_mixed_normal;
              tr_shared_spectral_books_fermion_list_mode; LENGTH_MAP] THEN
  ABBREV_TAC `dd = tr_shared_spectral_books_fermion_mode_degree (CONS h t) x y0` THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_ADD] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
   [GSYM(REWRITE_RULE[INT_ADD_LID] (SPECL [`a:int`; `b:int`; `&0:int`]
      TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL))] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_SUM_GEN THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC(FINITE_DELETE :: map (SPECL [`t:num list`; `h:num`])
   [TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_CREATE;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_ANNIHILATE]) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_creation_coeff;
              tr_shared_spectral_books_fermion_annihilation_coeff;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL] THEN
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_field_exponent]);;
