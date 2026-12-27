(* ========================================================================= *)
(* Batcher's bitonic sorting network: the recursive merge and sort on blocks *)
(* of 2 EXP b records (tr_batcher_merge, tr_batcher_sort), which permute     *)
(* the records and sort any block for a linear order (by the 0-1             *)
(* principle); comparator partners by XOR with a power of two                *)
(* (tr_batcher_partner); the addressed layers (one comparator layer per      *)
(* stride and phase) and the explicit list of layers (tr_batcher_layers)     *)
(* with its logbook of intermediate states (tr_batcher_logbook).             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A block of 2 EXP b records is x:num->A; only the values below           *)
(*   2 EXP b matter, and equations between blocks are stated pointwise below *)
(*   2 EXP b. The lower half of a block x is x itself (no constant); the     *)
(*   upper half and the join of two halves are tr_batcher_hi b and           *)
(*   tr_batcher_join b.                                                      *)
(* - The linear order is an explicit relation le:A->A->bool; theorems that   *)
(*   need its axioms assume totality, transitivity and antisymmetry. The     *)
(*   minimum of x and y is: if le x y then x else y; the maximum is: if      *)
(*   le x y then y else x. The direction flags up are booleans T and F.      *)
(* - That the network permutes the records is the existence of a             *)
(*   permutation p of the numbers below 2 EXP b with                         *)
(*   tr_batcher_sort le b up x i = x (p i) (TR_BATCHER_SORT_PERM).           *)
(*   Monotone is written out on the numbers below 2 EXP b                    *)
(*   (TR_BATCHER_SORT_MONOTONE).                                             *)
(* - Bit j of i is ODD(i DIV 2 EXP j); tr_batcher_partner j x (XOR with      *)
(*   2 EXP j) is defined by flipping that bit; it is a valid position by     *)
(*   TR_BATCHER_PARTNER_LT.                                                  *)
(* - A layer is a pair (j,a):num#num; the layers of tr_batcher_layers b      *)
(*   have FST below b (TR_BATCHER_LAYERS_LT). Running a list of layers is    *)
(*   tr_batcher_fold (one layer: tr_batcher_advance);                        *)
(*   tr_batcher_logbook le b x t is defined by recursion on t (the first t   *)
(*   layers folded), for t up to the length.                                 *)
(* - No constant stands for the first block of a state: it is the state      *)
(*   itself, a function on positions (so TR_BATCHER_ADVANCE_FIRST_BLOCK      *)
(*   states tr_batcher_advance as a layer tr_batcher_comparator_layer).      *)
(* - The pulse lemmas (Boolean bitonic sequences: TR_BATCHER_PULSE,          *)
(*   _SEGMENTS, _MERGE_PULSE, _SORT_BITS) are proof devices for              *)
(*   TR_BATCHER_SORT_MONOTONE.                                               *)
(* Priority: prioritize_num, natural-number arithmetic on positions.         *)
(* ========================================================================= *)
(* Pruned for this repository: 72 of the 84 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/permutations.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Blocks, halves and the recursive network.                                 *)
(* ------------------------------------------------------------------------- *)

let tr_batcher_hi = new_definition
 `tr_batcher_hi b (x:num->A) = \i. x (i + 2 EXP b)`;;

let tr_batcher_join = new_definition
 `tr_batcher_join b (x:num->A) y =
        \i. if i < 2 EXP b then x i else y (i - 2 EXP b)`;;

let TR_BATCHER_EXP_SUC_LEMMA = prove
 (`!b i. (i < 2 EXP b ==> i < 2 EXP SUC b) /\
         (i < 2 EXP b ==> i + 2 EXP b < 2 EXP SUC b) /\
         (i < 2 EXP SUC b /\ ~(i < 2 EXP b) ==> i - 2 EXP b < 2 EXP b) /\
         (~(i < 2 EXP b) ==> i - 2 EXP b + 2 EXP b = i)`,
  REWRITE_TAC[EXP] THEN ARITH_TAC);;

let tr_batcher_lower = new_definition
 `tr_batcher_lower (le:A->A->bool) up x y =
        if up then (if le x y then x else y) else (if le x y then y else x)`;;

let tr_batcher_upper = new_definition
 `tr_batcher_upper (le:A->A->bool) up x y =
        if up then (if le x y then y else x) else (if le x y then x else y)`;;

let tr_batcher_merge = define
 `(!le up x. tr_batcher_merge (le:A->A->bool) 0 up x = x) /\
  (!le b up x.
        tr_batcher_merge le (SUC b) up x =
        tr_batcher_join b
          (tr_batcher_merge le b up
             (\i. tr_batcher_lower le up (x i) (x (i + 2 EXP b))))
          (tr_batcher_merge le b up
             (\i. tr_batcher_upper le up (x i) (x (i + 2 EXP b)))))`;;

let tr_batcher_sort = define
 `(!le up x. tr_batcher_sort (le:A->A->bool) 0 up x = x) /\
  (!le b up x.
        tr_batcher_sort le (SUC b) up x =
        tr_batcher_merge le (SUC b) up
          (tr_batcher_join b (tr_batcher_sort le b T x)
                             (tr_batcher_sort le b F (tr_batcher_hi b x))))`;;

(* ------------------------------------------------------------------------- *)
(* Monotone maps commute with the network.                                   *)
(* ------------------------------------------------------------------------- *)

let TR_BATCHER_LOWER_UPPER = prove
 (`!(le:A->A->bool) up a c.
        tr_batcher_lower le up a c = (if (up <=> le a c) then a else c) /\
        tr_batcher_upper le up a c = (if (up <=> le a c) then c else a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_batcher_lower; tr_batcher_upper] THEN
  BOOL_CASES_TAC `up:bool` THEN ASM_CASES_TAC `(le:A->A->bool) a c` THEN
  ASM_REWRITE_TAC[]);;

let TR_BATCHER_MERGE_CONGR = prove
 (`!(le:A->A->bool) b up x y.
        (!i. i < 2 EXP b ==> x i = y i)
        ==> !i. i < 2 EXP b
                ==> tr_batcher_merge le b up x i = tr_batcher_merge le b up y i`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[tr_batcher_merge] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_merge; tr_batcher_join] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]) THEN
  ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA]);;

let TR_BATCHER_HI_O = prove
 (`!b (f:A->B) x. f o tr_batcher_hi b x = tr_batcher_hi b (f o x)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; tr_batcher_hi]);;

let TR_BATCHER_COMPARATOR_MAP = prove
 (`!(le:A->A->bool) (le':B->B->bool) f.
        (!x y. le x y \/ le y x) /\
        (!x y. le' x y /\ le' y x ==> x = y) /\
        (!x y. le x y ==> le' (f x) (f y))
        ==> !up a c. f(tr_batcher_lower le up a c) =
                     tr_batcher_lower le' up (f a) (f c) /\
                     f(tr_batcher_upper le up a c) =
                     tr_batcher_upper le' up (f a) (f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_batcher_lower; tr_batcher_upper] THEN
  ASM_SMT_TAC[]);;

let TR_BATCHER_MERGE_MAP_LEMMA = prove
 (`!(le:A->A->bool) (le':B->B->bool) f.
        (!up a c. f(tr_batcher_lower le up a c) =
                  tr_batcher_lower le' up (f a) (f c) /\
                  f(tr_batcher_upper le up a c) =
                  tr_batcher_upper le' up (f a) (f c))
        ==> !b up x i. i < 2 EXP b
                       ==> f(tr_batcher_merge le b up x i) =
                           tr_batcher_merge le' b up (f o x) i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[tr_batcher_merge; o_THM]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_merge; tr_batcher_join] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA] THEN
  REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[]);;

let TR_BATCHER_SORT_MAP = prove
 (`!(le:A->A->bool) (le':B->B->bool) f b up x.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y) /\
        (!x y. le' x y \/ le' y x) /\
        (!x y z. le' x y /\ le' y z ==> le' x z) /\
        (!x y. le' x y /\ le' y x ==> x = y) /\
        (!x y. le x y ==> le' (f x) (f y))
        ==> !i. i < 2 EXP b
                ==> f(tr_batcher_sort le b up x i) =
                    tr_batcher_sort le' b up (f o x) i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b up x i. i < 2 EXP b
               ==> (f:A->B)(tr_batcher_merge le b up x i) =
                   tr_batcher_merge le' b up (f o x) i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BATCHER_MERGE_MAP_LEMMA; TR_BATCHER_COMPARATOR_MAP];
    ALL_TAC] THEN
  SPEC_TAC(`x:num->A`,`x:num->A`) THEN SPEC_TAC(`up:bool`,`up:bool`) THEN
  SPEC_TAC(`b:num`,`b:num`) THEN
  INDUCT_TAC THENL [REWRITE_TAC[tr_batcher_sort; o_THM]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_sort] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    TR_BATCHER_MERGE_CONGR) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; tr_batcher_join] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA; TR_BATCHER_HI_O]);;

(* ------------------------------------------------------------------------- *)
(* The network permutes the records of a block.                              *)
(* ------------------------------------------------------------------------- *)

let TR_BATCHER_JOIN_PERMUTES = prove
 (`!b p q. p permutes {i | i < 2 EXP b} /\ q permutes {i | i < 2 EXP b}
           ==> (\i. if i < 2 EXP b then p i
                    else if i < 2 EXP SUC b then q (i - 2 EXP b) + 2 EXP b
                    else i) permutes {i | i < 2 EXP SUC b}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (LABEL_TAC "q")) THEN
  SUBGOAL_THEN
   `(!i. (p:num->num) i < 2 EXP b <=> i < 2 EXP b) /\
    (!i. (q:num->num) i < 2 EXP b <=> i < 2 EXP b) /\
    (!i j. (p:num->num) i = p j <=> i = j) /\
    (!i j. (q:num->num) i = q j <=> i = j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE];
    ALL_TAC] THEN
  SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[EXP; EQ_ADD_RCANCEL]);;

let TR_BATCHER_SWAP_PERMUTES = prove
 (`!b (t:num->bool).
        (\i. if i < 2 EXP b then (if t i then i else i + 2 EXP b)
             else if i < 2 EXP SUC b
                  then (if t (i - 2 EXP b) then i else i - 2 EXP b)
             else i) permutes {i | i < 2 EXP SUC b}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC PERMUTES_INVOLUTION THEN
  REWRITE_TAC[IN_ELIM_THM; EXP] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
  ASM_SMT_TAC[]);;

let TR_BATCHER_MERGE_PERM = prove
 (`!(le:A->A->bool) b up x.
        ?p. p permutes {i | i < 2 EXP b} /\
            !i. i < 2 EXP b ==> tr_batcher_merge le b up x i = x (p i)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `I:num->num` THEN
    REWRITE_TAC[PERMUTES_I; tr_batcher_merge; I_THM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`up:bool`; `x:num->A`] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p1:num->num` STRIP_ASSUME_TAC o SPECL
   [`up:bool`;
    `\i. tr_batcher_lower (le:A->A->bool) up (x i) (x (i + 2 EXP b))`]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p2:num->num` STRIP_ASSUME_TAC o SPECL
   [`up:bool`;
    `\i. tr_batcher_upper (le:A->A->bool) up (x i) (x (i + 2 EXP b))`]) THEN
  SUBGOAL_THEN
   `(!i. (p1:num->num) i < 2 EXP b <=> i < 2 EXP b) /\
    (!i. (p2:num->num) i < 2 EXP b <=> i < 2 EXP b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `t = \i. (up <=> (le:A->A->bool) (x i) (x (i + 2 EXP b)))` THEN
  SUBGOAL_THEN
   `!j. (t:num->bool) j <=> (up <=> (le:A->A->bool) (x j) (x (j + 2 EXP b)))`
  ASSUME_TAC THENL [EXPAND_TAC "t" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `jn = \i. if i < 2 EXP b then (p1:num->num) i
             else if i < 2 EXP SUC b then (p2:num->num) (i - 2 EXP b) + 2 EXP b
             else i` THEN
  ABBREV_TAC
   `sw = \i. if i < 2 EXP b then (if (t:num->bool) i then i else i + 2 EXP b)
             else if i < 2 EXP SUC b
                  then (if t (i - 2 EXP b) then i else i - 2 EXP b)
             else i` THEN
  SUBGOAL_THEN
   `(!i. i < 2 EXP b ==> (jn:num->num) i = p1 i) /\
    (!i. ~(i < 2 EXP b) /\ i < 2 EXP SUC b
         ==> jn i = (p2:num->num) (i - 2 EXP b) + 2 EXP b) /\
    (!i. i < 2 EXP b
         ==> (sw:num->num) i = (if (t:num->bool) i then i else i + 2 EXP b)) /\
    (!i. ~(i < 2 EXP b) /\ i < 2 EXP SUC b
         ==> sw i = (if t (i - 2 EXP b) then i else i - 2 EXP b))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["jn"; "sw"] THEN SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(sw:num->num) o (jn:num->num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_COMPOSE THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BATCHER_JOIN_PERMUTES];
      EXPAND_TAC "sw" THEN REWRITE_TAC[TR_BATCHER_SWAP_PERMUTES]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_batcher_merge; tr_batcher_join; o_THM] THEN
  ASM_CASES_TAC `i < 2 EXP b` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[TR_BATCHER_LOWER_UPPER] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i - 2 EXP b < 2 EXP b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA]; ALL_TAC] THEN
  SUBGOAL_THEN `(p2:num->num) (i - 2 EXP b) + 2 EXP b < 2 EXP SUC b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL TR_BATCHER_EXP_SUC_LEMMA))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BATCHER_LOWER_UPPER; ARITH_RULE `~(a + n < n)`; ADD_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TR_BATCHER_SORT_PERM = prove
 (`!(le:A->A->bool) b up x.
        ?p. p permutes {i | i < 2 EXP b} /\
            !i. i < 2 EXP b ==> tr_batcher_sort le b up x i = x (p i)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `I:num->num` THEN
    REWRITE_TAC[PERMUTES_I; tr_batcher_sort; I_THM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`up:bool`; `x:num->A`] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p1:num->num` STRIP_ASSUME_TAC o SPECL
   [`T`; `x:num->A`]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p2:num->num` STRIP_ASSUME_TAC o SPECL
   [`F`; `tr_batcher_hi b (x:num->A)`]) THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `SUC b`; `up:bool`;
                 `tr_batcher_join b (tr_batcher_sort (le:A->A->bool) b T x)
                    (tr_batcher_sort le b F (tr_batcher_hi b x))`]
    TR_BATCHER_MERGE_PERM) THEN
  DISCH_THEN(X_CHOOSE_THEN `pm:num->num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `jn = \i. if i < 2 EXP b then (p1:num->num) i
             else if i < 2 EXP SUC b then (p2:num->num) (i - 2 EXP b) + 2 EXP b
             else i` THEN
  SUBGOAL_THEN
   `(!i. i < 2 EXP b ==> (jn:num->num) i = p1 i) /\
    (!i. ~(i < 2 EXP b) /\ i < 2 EXP SUC b
         ==> jn i = (p2:num->num) (i - 2 EXP b) + 2 EXP b)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "jn" THEN SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(jn:num->num) o (pm:num->num)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[PERMUTES_COMPOSE; TR_BATCHER_JOIN_PERMUTES];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_batcher_sort; o_THM] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(pm:num->num) i < 2 EXP SUC b` MP_TAC THENL
   [UNDISCH_TAC `(pm:num->num) permutes {i | i < 2 EXP SUC b}` THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o MATCH_MP PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_batcher_join; TR_BATCHER_EXP_SUC_LEMMA; tr_batcher_hi]);;

(* ------------------------------------------------------------------------- *)
(* Correctness.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_BATCHER_EXP_POS = prove
 (`!b. 0 < 2 EXP b`,
  REWRITE_TAC[LT_NZ; EXP_EQ_0; ARITH_EQ]);;

let TR_BATCHER_BOOL_LOWER_UPPER = prove
 (`!up p q. tr_batcher_lower (\a c. a ==> c) up p q =
            (if up then p /\ q else p \/ q) /\
            tr_batcher_upper (\a c. a ==> c) up p q =
            (if up then p \/ q else p /\ q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_batcher_lower; tr_batcher_upper] THEN
  MAP_EVERY BOOL_CASES_TAC [`up:bool`; `p:bool`; `q:bool`] THEN
  REWRITE_TAC[]);;

let TR_BATCHER_PULSE = prove
 (`!n s k i.
        0 < n
        ==> (((i + s) MOD (2 * n) < k /\ ((i + n) + s) MOD (2 * n) < k) <=>
             (i + s) MOD n < k - n) /\
            (((i + s) MOD (2 * n) < k \/ ((i + n) + s) MOD (2 * n) < k) <=>
             (i + s) MOD n < MIN k n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`i + s:num`; `2 * n`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = (i + s) DIV (2 * n)` THEN
  ABBREV_TAC `r = (i + s) MOD (2 * n)` THEN STRIP_TAC THEN
  ASM_CASES_TAC `r < n` THENL
   [SUBGOAL_THEN `(i + s) MOD n = r /\ ((i + n) + s) MOD (2 * n) = r + n`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_UNIQ THENL
       [EXISTS_TAC `2 * q`; EXISTS_TAC `q:num`] THEN ASM_ARITH_TAC;
      REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `(i + s) MOD n = r - n /\ ((i + n) + s) MOD (2 * n) = r - n`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_UNIQ THENL
       [EXISTS_TAC `2 * q + 1`; EXISTS_TAC `q + 1`] THEN ASM_ARITH_TAC;
      REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC]]);;

let TR_BATCHER_SEGMENTS = prove
 (`!n k t i.
        k <= n /\ t <= n /\ i < 2 * n
        ==> ((i + (2 * n - (n - k))) MOD (2 * n) < k + t <=>
             (if i < n then n - k <= i else i - n < t))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i < n - k` THENL
   [ASM_SMT_TAC[MOD_LT];
    SUBGOAL_THEN `(i + (2 * n - (n - k))) MOD (2 * n) = i - (n - k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let TR_BATCHER_MERGE_PULSE = prove
 (`!s b up k.
        k <= 2 EXP b
        ==> !i. i < 2 EXP b
                ==> (tr_batcher_merge (\a c. a ==> c) b up
                       (\i. (i + s) MOD 2 EXP b < k) i <=>
                     (if up then 2 EXP b - k <= i else i < k))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[tr_batcher_merge; EXP; MOD_1;
                ARITH_RULE `i < 1 <=> i = 0`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP]) THEN
  SUBGOAL_THEN `k - 2 EXP b <= 2 EXP b /\ MIN k (2 EXP b) <= 2 EXP b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(i < 2 EXP b) ==> i - 2 EXP b < 2 EXP b` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_batcher_merge; tr_batcher_join;
              TR_BATCHER_BOOL_LOWER_UPPER] THEN
  REWRITE_TAC[EXP] THEN
  SIMP_TAC[TR_BATCHER_PULSE; TR_BATCHER_EXP_POS] THEN
  BOOL_CASES_TAC `up:bool` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `i < 2 EXP b` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MIN] THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TR_BATCHER_SORT_BITS = prove
 (`!b up z. ?k. k <= 2 EXP b /\
                !i. i < 2 EXP b
                    ==> (tr_batcher_sort (\a c. a ==> c) b up z i <=>
                         (if up then 2 EXP b - k <= i else i < k))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN EXISTS_TAC `if (z:num->bool) 0 then 1 else 0` THEN
    REWRITE_TAC[tr_batcher_sort; EXP; ARITH_RULE `i < 1 <=> i = 0`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k1:num` STRIP_ASSUME_TAC o
    SPECL [`T`; `z:num->bool`]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k2:num` STRIP_ASSUME_TAC o
    SPECL [`F`; `tr_batcher_hi b (z:num->bool)`]) THEN
  EXISTS_TAC `k1 + k2:num` THEN CONJ_TAC THENL
   [REWRITE_TAC[EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[tr_batcher_sort] THEN
  MP_TAC(ISPECL
   [`\a c:bool. a ==> c`; `SUC b`; `up:bool`;
    `tr_batcher_join b (tr_batcher_sort (\a c. a ==> c) b T z)
       (tr_batcher_sort (\a c. a ==> c) b F (tr_batcher_hi b z))`;
    `\i. (i + (2 * 2 EXP b - (2 EXP b - k1))) MOD 2 EXP SUC b < k1 + k2`]
    TR_BATCHER_MERGE_CONGR) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < 2 * 2 EXP b` ASSUME_TAC THENL
     [UNDISCH_TAC `j < 2 EXP SUC b` THEN REWRITE_TAC[EXP]; ALL_TAC] THEN
    REWRITE_TAC[tr_batcher_join; EXP] THEN
    ASM_SMT_TAC[TR_BATCHER_SEGMENTS];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(SPECL [`2 * 2 EXP b - (2 EXP b - k1)`; `SUC b`; `up:bool`;
                `k1 + k2:num`] TR_BATCHER_MERGE_PULSE) THEN
  ANTS_TAC THENL [REWRITE_TAC[EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

let TR_BATCHER_SORT_MONOTONE = prove
 (`!(le:A->A->bool) b x.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> !i j. i <= j /\ j < 2 EXP b
                  ==> le (tr_batcher_sort le b T x i)
                         (tr_batcher_sort le b T x j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `c0 = tr_batcher_sort (le:A->A->bool) b T x i` THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `\a c:bool. a ==> c`;
                 `(le:A->A->bool) c0`; `b:num`; `T`; `x:num->A`]
    TR_BATCHER_SORT_MAP) THEN
  ASM_SMT_TAC[TR_BATCHER_SORT_BITS]);;

(* A sorted block is left unchanged (TR_BATCHER_SORT_EQ_SELF).               *)

let TR_BATCHER_DOWNSET_CARD = prove
 (`!D n. D SUBSET {j | j < n} /\ (!i j. j IN D /\ i <= j ==> i IN D)
         ==> !m. m IN D <=> m < CARD D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "down")) THEN
  SUBGOAL_THEN `?k. ~(k IN (D:num->bool)) /\ !m. m < k ==> m IN D`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `\k. ~(k IN (D:num->bool))` num_WOP) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `n:num` THEN ASM_SMT_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `D = {j:num | j < k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN
    EQ_TAC THEN DISCH_TAC THENL
     [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(k IN (D:num->bool))` THEN REWRITE_TAC[] THEN
      USE_THEN "down" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[CARD_NUMSEG_LT; IN_ELIM_THM]]);;

let TR_BATCHER_PERM_CARD = prove
 (`!p s (P:num->bool).
        FINITE s /\ p permutes s
        ==> CARD {j | j IN s /\ P (p j)} = CARD {j | j IN s /\ P j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN
   `(!x. (p:num->num) x IN s <=> x IN s) /\
    (!x. inverse (p:num->num) x IN s <=> x IN s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{j | j IN s /\ P j} = IMAGE (p:num->num) {j | j IN s /\ P (p j)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:num` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `inverse (p:num->num) y` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]) THEN
    MESON_TAC[]]);;

let TR_BATCHER_SORTED_CUT = prove
 (`!(le:A->A->bool) n x c.
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!i j. i <= j /\ j < n ==> le (x i) (x j))
        ==> !m. m < n ==> (le (x m) c <=> m < CARD {j | j < n /\ le (x j) c})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{j | j < n /\ (le:A->A->bool) (x j) c}`; `n:num`]
    TR_BATCHER_DOWNSET_CARD) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[];
      REPEAT STRIP_TAC THENL
       [ASM_ARITH_TAC;
        MATCH_MP_TAC(ASSUME
         `!x y z. (le:A->A->bool) x y /\ le y z ==> le x z`) THEN
        EXISTS_TAC `(x:num->A) j` THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_BATCHER_SORTED_PERM_EQ = prove
 (`!(le:A->A->bool) n x y p.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y) /\
        p permutes {i | i < n} /\
        (!i. i < n ==> y i = x (p i)) /\
        (!i j. i <= j /\ j < n ==> le (x i) (x j)) /\
        (!i j. i <= j /\ j < n ==> le (y i) (y j))
        ==> !i. i < n ==> y i = x i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. CARD {j | j < n /\ (le:A->A->bool) (y j) c} =
        CARD {j | j < n /\ le (x j) c}`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN
    MP_TAC(ISPECL [`p:num->num`; `{i:num | i < n}`;
                   `\v. (le:A->A->bool) ((x:num->A) v) c`] TR_BATCHER_PERM_CARD) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_BATCHER_SORTED_CUT]);;

let TR_BATCHER_SORT_EQ_SELF = prove
 (`!(le:A->A->bool) b x.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y) /\
        (!i j. i <= j /\ j < 2 EXP b ==> le (x i) (x j))
        ==> !i. i < 2 EXP b ==> tr_batcher_sort le b T x i = x i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `b:num`; `T`; `x:num->A`]
    TR_BATCHER_SORT_PERM) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_BATCHER_SORTED_PERM_EQ THEN
  MAP_EVERY EXISTS_TAC [`le:A->A->bool`; `p:num->num`] THEN
  ASM_SMT_TAC[TR_BATCHER_SORT_MONOTONE]);;

(* ------------------------------------------------------------------------- *)
(* Comparator partners.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_batcher_partner = new_definition
 `tr_batcher_partner j x =
        if ODD(x DIV 2 EXP j) then x - 2 EXP j else x + 2 EXP j`;;

let TR_BATCHER_PARTNER_LT = prove
 (`!b j x. x < 2 EXP b /\ j < b ==> tr_batcher_partner j x < 2 EXP b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_partner] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP b = 2 EXP j * 2 * 2 EXP (b - j - 1)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[EXP_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP j = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`2 EXP j`; `x + 2 EXP j`; `2 * 2 EXP (b - j - 1)`]
    RDIV_LT_EQ) THEN
  MP_TAC(SPECL [`2 EXP j`; `x:num`; `2 * 2 EXP (b - j - 1)`] RDIV_LT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(x + 2 EXP j) DIV 2 EXP j = x DIV 2 EXP j + 1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`1`; `x:num`; `2 EXP j`] (el 2 (CONJUNCTS DIV_MULT_ADD))) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  UNDISCH_TAC `x DIV 2 EXP j < 2 * 2 EXP (b - j - 1)` THEN
  UNDISCH_TAC `~ODD (x DIV 2 EXP j)` THEN
  SPEC_TAC(`x DIV 2 EXP j`,`q:num`) THEN
  REWRITE_TAC[NOT_ODD; EVEN_EXISTS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m < 2 EXP (b - j - 1)` MP_TAC THEN ASM_ARITH_TAC);;

let TR_BATCHER_PARTNER_LOCAL = prove
 (`!site h j off.
        off < 2 EXP h /\ j < h
        ==> tr_batcher_partner j (site * 2 EXP h + off) =
            site * 2 EXP h + tr_batcher_partner j off`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_partner] THEN
  SUBGOAL_THEN `site * 2 EXP h = (2 * site * 2 EXP (h - j - 1)) * 2 EXP j`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[EXP_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP j = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD] THEN
  ASM_SMT_TAC[ODD_ADD; ODD_MULT; DIV_LT]);;

let TR_BATCHER_PARTNER_CROSS = prove
 (`!site h j off.
        off < 2 EXP h /\ h <= j
        ==> tr_batcher_partner j (site * 2 EXP h + off) =
            tr_batcher_partner (j - h) site * 2 EXP h + off`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_partner] THEN
  SUBGOAL_THEN `2 EXP j = 2 EXP (j - h) * 2 EXP h` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP h = 0) /\ ~(2 EXP (j - h) = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(site * 2 EXP h + off) DIV 2 EXP j = site DIV 2 EXP (j - h)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[DIV_DIV; DIV_MULT_ADD; DIV_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RIGHT_ADD_DISTRIB]);;

let TR_BATCHER_PARTNER_LO = prove
 (`!j i. i < 2 EXP j ==> tr_batcher_partner j i = i + 2 EXP j`,
  SIMP_TAC[tr_batcher_partner; DIV_LT; ARITH_ODD]);;

let TR_BATCHER_PARTNER_HI = prove
 (`!j i. i < 2 EXP j ==> tr_batcher_partner j (i + 2 EXP j) = i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_batcher_partner] THEN
  SUBGOAL_THEN `(i + 2 EXP j) DIV 2 EXP j = 1` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC;
    REWRITE_TAC[ARITH_ODD; ADD_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* Addressed layers.                                                         *)
(* ------------------------------------------------------------------------- *)

let tr_batcher_block = new_definition
 `tr_batcher_block k site (x:num->A) = \i. x (site * 2 EXP k + i)`;;

let tr_batcher_comparator_layer = new_definition
 `tr_batcher_comparator_layer (le:A->A->bool) j (direction:num->bool)
                              (x:num->A) i =
        if i < tr_batcher_partner j i
        then tr_batcher_lower le (direction i) (x i)
                              (x (tr_batcher_partner j i))
        else tr_batcher_upper le (direction i) (x (tr_batcher_partner j i))
                              (x i)`;;

let tr_batcher_run_strides = define
 `(!le direction x.
        tr_batcher_run_strides (le:A->A->bool) 0 direction x = x) /\
  (!le k direction x.
        tr_batcher_run_strides le (SUC k) direction x =
        tr_batcher_run_strides le k direction
          (tr_batcher_comparator_layer le k direction x))`;;

let TR_BATCHER_SITE_LEMMA = prove
 (`!site k j. (2 * site) * 2 EXP k + j = site * 2 EXP SUC k + j /\
              (2 * site + 1) * 2 EXP k + j = site * 2 EXP SUC k + j + 2 EXP k`,
  REWRITE_TAC[EXP] THEN ARITH_TAC);;

let TR_BATCHER_STRIDE_LEFT = prove
 (`!(le:A->A->bool) k site direction x up.
        (!i. i < 2 EXP SUC k ==> direction (site * 2 EXP SUC k + i) = up)
        ==> !i. i < 2 EXP k
                ==> tr_batcher_comparator_layer le k direction x
                      (site * 2 EXP SUC k + i) =
                    tr_batcher_lower le up (x (site * 2 EXP SUC k + i))
                      (x (site * 2 EXP SUC k + i + 2 EXP k))`,
  ASM_SMT_TAC[tr_batcher_comparator_layer; TR_BATCHER_EXP_SUC_LEMMA;
    TR_BATCHER_PARTNER_LOCAL; TR_BATCHER_PARTNER_LO]);;

let TR_BATCHER_STRIDE_RIGHT = prove
 (`!(le:A->A->bool) k site direction x up.
        (!i. i < 2 EXP SUC k ==> direction (site * 2 EXP SUC k + i) = up)
        ==> !i. i < 2 EXP k
                ==> tr_batcher_comparator_layer le k direction x
                      (site * 2 EXP SUC k + i + 2 EXP k) =
                    tr_batcher_upper le up (x (site * 2 EXP SUC k + i))
                      (x (site * 2 EXP SUC k + i + 2 EXP k))`,
  ASM_SMT_TAC[tr_batcher_comparator_layer; TR_BATCHER_EXP_SUC_LEMMA;
    TR_BATCHER_PARTNER_LOCAL; TR_BATCHER_PARTNER_HI]);;

let TR_BATCHER_BLOCK_RUN_STRIDES = prove
 (`!(le:A->A->bool) k site direction x up.
        (!i. i < 2 EXP k ==> direction (site * 2 EXP k + i) = up)
        ==> !i. i < 2 EXP k
                ==> tr_batcher_block k site
                      (tr_batcher_run_strides le k direction x) i =
                    tr_batcher_merge le k up (tr_batcher_block k site x) i`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[tr_batcher_run_strides; tr_batcher_merge]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_batcher_block]) THEN
  REWRITE_TAC[tr_batcher_block; tr_batcher_run_strides; tr_batcher_merge;
              tr_batcher_join] THEN
  ASM_CASES_TAC `i < 2 EXP k` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`2 * site`; `direction:num->bool`;
      `tr_batcher_comparator_layer (le:A->A->bool) k direction x`;
      `up:bool`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_BATCHER_SITE_LEMMA; TR_BATCHER_EXP_SUC_LEMMA];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[TR_BATCHER_SITE_LEMMA] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      TR_BATCHER_MERGE_CONGR) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL TR_BATCHER_STRIDE_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `i - 2 EXP k < 2 EXP k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2 * site + 1`; `direction:num->bool`;
    `tr_batcher_comparator_layer (le:A->A->bool) k direction x`;
    `up:bool`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BATCHER_SITE_LEMMA; TR_BATCHER_EXP_SUC_LEMMA];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i - 2 EXP k`) THEN
  ASM_REWRITE_TAC[TR_BATCHER_SITE_LEMMA] THEN
  ASM_SIMP_TAC[TR_BATCHER_EXP_SUC_LEMMA] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    TR_BATCHER_MERGE_CONGR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_BATCHER_STRIDE_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]));;

let tr_batcher_phase_direction = new_definition
 `tr_batcher_phase_direction a i <=> (i DIV 2 EXP a) MOD 2 = 0`;;

let TR_BATCHER_PHASE_DIRECTION_BLOCK = prove
 (`!a site i.
        i < 2 EXP a
        ==> (tr_batcher_phase_direction a (site * 2 EXP a + i) <=>
             site MOD 2 = 0)`,
  SIMP_TAC[tr_batcher_phase_direction; DIV_MULT_ADD; DIV_LT; EXP_EQ_0;
           ARITH_EQ; ADD_CLAUSES]);;

let tr_batcher_run_phases = define
 `(!le x. tr_batcher_run_phases (le:A->A->bool) 0 x = x) /\
  (!le a x.
        tr_batcher_run_phases le (SUC a) x =
        tr_batcher_run_strides le (SUC a) (tr_batcher_phase_direction (SUC a))
          (tr_batcher_run_phases le a x))`;;

let TR_BATCHER_BLOCK_HALVES = prove
 (`!a site (x:num->A).
        tr_batcher_block a (2 * site) x = tr_batcher_block (SUC a) site x /\
        tr_batcher_block a (2 * site + 1) x =
        tr_batcher_hi a (tr_batcher_block (SUC a) site x)`,
  REWRITE_TAC[FUN_EQ_THM; tr_batcher_block; tr_batcher_hi;
              TR_BATCHER_SITE_LEMMA]);;

let TR_BATCHER_BLOCK_RUN_PHASES = prove
 (`!(le:A->A->bool) a site x.
        !i. i < 2 EXP a
            ==> tr_batcher_block a site (tr_batcher_run_phases le a x) i =
                tr_batcher_sort le a (site MOD 2 = 0)
                  (tr_batcher_block a site x) i`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[tr_batcher_run_phases; tr_batcher_sort]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_batcher_run_phases; tr_batcher_sort] THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `SUC a`; `site:num`;
                 `tr_batcher_phase_direction (SUC a)`;
                 `tr_batcher_run_phases (le:A->A->bool) a x`; `site MOD 2 = 0`]
    TR_BATCHER_BLOCK_RUN_STRIDES) THEN
  ANTS_TAC THENL [SIMP_TAC[TR_BATCHER_PHASE_DIRECTION_BLOCK]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    TR_BATCHER_MERGE_CONGR) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_batcher_join] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL TR_BATCHER_BLOCK_HALVES))] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM EVEN_MOD; EVEN_DOUBLE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL TR_BATCHER_BLOCK_HALVES))] THEN
  SUBGOAL_THEN
   `tr_batcher_block (SUC a) site (tr_batcher_run_phases (le:A->A->bool) a x) j =
    tr_batcher_block a (2 * site + 1) (tr_batcher_run_phases le a x)
      (j - 2 EXP a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_batcher_block; TR_BATCHER_SITE_LEMMA] THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_BATCHER_EXP_SUC_LEMMA; EVEN_ADD; EVEN_DOUBLE]);;

(* ------------------------------------------------------------------------- *)
(* The explicit-layer API.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_BATCHER_PHASE_DIRECTION_EQ = prove
 (`!a i. tr_batcher_phase_direction a i <=> ~ODD(i DIV 2 EXP a)`,
  REWRITE_TAC[tr_batcher_phase_direction; GSYM EVEN_MOD; NOT_ODD]);;

let TR_BATCHER_LT_PARTNER_IFF = prove
 (`!j i. i < tr_batcher_partner j i <=> ~ODD(i DIV 2 EXP j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_batcher_partner] THEN
  MP_TAC(SPEC `j:num` TR_BATCHER_EXP_POS) THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TR_BATCHER_COMPARATOR_LAYER_EQ = prove
 (`!(le:A->A->bool) j a x i.
        (!x y. le x y \/ le y x) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> tr_batcher_comparator_layer le j (tr_batcher_phase_direction a) x i =
            if (ODD(i DIV 2 EXP j) <=> ODD(i DIV 2 EXP a))
            then (if le (x i) (x (tr_batcher_partner j i))
                  then x i else x (tr_batcher_partner j i))
            else (if le (x i) (x (tr_batcher_partner j i))
                  then x (tr_batcher_partner j i) else x i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_batcher_comparator_layer; TR_BATCHER_LT_PARTNER_IFF;
              TR_BATCHER_PHASE_DIRECTION_EQ; tr_batcher_lower;
              tr_batcher_upper] THEN
  ASM_SMT_TAC[]);;

let tr_batcher_layer_min_sel = new_definition
 `tr_batcher_layer_min_sel (l:num#num) i <=>
        (ODD(i DIV 2 EXP FST l) <=> ODD(i DIV 2 EXP SND l))`;;

let tr_batcher_advance = new_definition
 `tr_batcher_advance (le:A->A->bool) (x:num->A) (l:num#num) =
        \i. if tr_batcher_layer_min_sel l i
            then (if le (x i) (x (tr_batcher_partner (FST l) i))
                  then x i else x (tr_batcher_partner (FST l) i))
            else (if le (x i) (x (tr_batcher_partner (FST l) i))
                  then x (tr_batcher_partner (FST l) i) else x i)`;;

let TR_BATCHER_ADVANCE_FIRST_BLOCK = prove
 (`!(le:A->A->bool) x l i.
        (!x y. le x y \/ le y x) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> tr_batcher_advance le x l i =
            tr_batcher_comparator_layer le (FST l)
              (tr_batcher_phase_direction (SND l)) x i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `FST(l:num#num)`; `SND(l:num#num)`;
                 `x:num->A`; `i:num`] TR_BATCHER_COMPARATOR_LAYER_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tr_batcher_advance; tr_batcher_layer_min_sel]);;

let tr_batcher_fold = define
 `(!le x. tr_batcher_fold (le:A->A->bool) x [] = x) /\
  (!le x l ls.
        tr_batcher_fold le x (CONS l ls) =
        tr_batcher_fold le (tr_batcher_advance le x l) ls)`;;

let tr_batcher_strides = define
 `(!a. tr_batcher_strides (a:num) 0 = []) /\
  (!a k. tr_batcher_strides (a:num) (SUC k) =
         CONS (k,a) (tr_batcher_strides a k))`;;

let TR_BATCHER_LENGTH_STRIDES = prove
 (`!a k. LENGTH(tr_batcher_strides a k) = k`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[tr_batcher_strides; LENGTH]);;

let TR_BATCHER_STRIDES_FOLD = prove
 (`!(le:A->A->bool) a k x i.
        (!x y. le x y \/ le y x) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> tr_batcher_fold le x (tr_batcher_strides a k) i =
            tr_batcher_run_strides le k (tr_batcher_phase_direction a) x i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`x:num->A`,`x:num->A`) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[tr_batcher_strides; tr_batcher_fold;
                  tr_batcher_run_strides] THEN
  ASM_SMT_TAC[FUN_EQ_THM; TR_BATCHER_ADVANCE_FIRST_BLOCK]);;

let tr_batcher_phases = define
 `(tr_batcher_phases 0 = []) /\
  (!a. tr_batcher_phases (SUC a) =
       APPEND (tr_batcher_phases a) (tr_batcher_strides (SUC a) (SUC a)))`;;

let TR_BATCHER_LENGTH_PHASES = prove
 (`!a. LENGTH(tr_batcher_phases a) <= a EXP 2`,
  INDUCT_TAC THEN
  REWRITE_TAC[tr_batcher_phases; LENGTH; LENGTH_APPEND;
              TR_BATCHER_LENGTH_STRIDES; LE_0] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[EXP_2] THEN ARITH_TAC);;

let TR_BATCHER_FOLD_APPEND = prove
 (`!(le:A->A->bool) l1 l2 x.
        tr_batcher_fold le x (APPEND l1 l2) =
        tr_batcher_fold le (tr_batcher_fold le x l1) l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; tr_batcher_fold]);;

let TR_BATCHER_PHASES_FOLD = prove
 (`!(le:A->A->bool) a x i.
        (!x y. le x y \/ le y x) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> tr_batcher_fold le x (tr_batcher_phases a) i =
            tr_batcher_run_phases le a x i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  SPEC_TAC(`x:num->A`,`x:num->A`) THEN SPEC_TAC(`a:num`,`a:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[tr_batcher_phases; tr_batcher_fold; tr_batcher_run_phases;
              TR_BATCHER_FOLD_APPEND] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `SUC a`; `SUC a`;
                 `tr_batcher_fold (le:A->A->bool) x (tr_batcher_phases a)`;
                 `i:num`] TR_BATCHER_STRIDES_FOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM]);;

let tr_batcher_layers = new_definition
 `tr_batcher_layers b = tr_batcher_phases b`;;

let TR_BATCHER_LENGTH_LAYERS = prove
 (`!b. LENGTH(tr_batcher_layers b) <= b EXP 2`,
  REWRITE_TAC[tr_batcher_layers; TR_BATCHER_LENGTH_PHASES]);;

let TR_BATCHER_MEM_STRIDES = prove
 (`!a k l. MEM l (tr_batcher_strides a k) ==> FST l < k`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[tr_batcher_strides; MEM] THEN
  X_GEN_TAC `l:num#num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[FST] THENL
   [ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num#num`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC]);;

let TR_BATCHER_MEM_PHASES = prove
 (`!a l. MEM l (tr_batcher_phases a) ==> FST l < a`,
  INDUCT_TAC THEN REWRITE_TAC[tr_batcher_phases; MEM; MEM_APPEND] THEN
  X_GEN_TAC `l:num#num` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `l:num#num`) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ASM_MESON_TAC[TR_BATCHER_MEM_STRIDES]]);;

let TR_BATCHER_LAYERS_LT = prove
 (`!b t. t < LENGTH(tr_batcher_layers b)
         ==> FST(EL t (tr_batcher_layers b)) < b`,
  REWRITE_TAC[tr_batcher_layers] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_BATCHER_MEM_PHASES THEN MATCH_MP_TAC MEM_EL THEN
  ASM_REWRITE_TAC[]);;

let TR_BATCHER_LAYERS_FOLD = prove
 (`!(le:A->A->bool) b x.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> !i. i < 2 EXP b
                ==> tr_batcher_fold le x (tr_batcher_layers b) i =
                    tr_batcher_sort le b T x i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_batcher_layers] THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `b:num`; `x:num->A`; `i:num`]
    TR_BATCHER_PHASES_FOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`le:A->A->bool`; `b:num`; `0`; `x:num->A`]
    TR_BATCHER_BLOCK_RUN_PHASES) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[tr_batcher_block; MULT_CLAUSES; ADD_CLAUSES; MOD_0; ETA_AX]);;

let tr_batcher_logbook = define
 `(!le b x. tr_batcher_logbook (le:A->A->bool) b x 0 = x) /\
  (!le b x t.
        tr_batcher_logbook le b x (SUC t) =
        tr_batcher_advance le (tr_batcher_logbook le b x t)
                           (EL t (tr_batcher_layers b)))`;;

let TR_BATCHER_LOGBOOK_FIRST = prove
 (`!(le:A->A->bool) b x. tr_batcher_logbook le b x 0 = x`,
  REWRITE_TAC[tr_batcher_logbook]);;

let TR_BATCHER_FOLD_STEPS = prove
 (`!(le:A->A->bool) L x w.
        w 0 = x /\
        (!t. t < LENGTH L ==> w (SUC t) = tr_batcher_advance le (w t) (EL t L))
        ==> w (LENGTH L) = tr_batcher_fold le x L`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; tr_batcher_fold] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`tr_batcher_advance (le:A->A->bool) x h`;
    `\n. (w:num->num->A) (SUC n)`]) THEN
  ASM_SMT_TAC[EL]);;

let TR_BATCHER_LOGBOOK_LAST = prove
 (`!(le:A->A->bool) b x.
        (!x y. le x y \/ le y x) /\
        (!x y z. le x y /\ le y z ==> le x z) /\
        (!x y. le x y /\ le y x ==> x = y)
        ==> !i. i < 2 EXP b
                ==> tr_batcher_logbook le b x (LENGTH(tr_batcher_layers b)) i =
                    tr_batcher_sort le b T x i`,
  ASM_SMT_TAC[TR_BATCHER_FOLD_STEPS; tr_batcher_logbook; TR_BATCHER_LAYERS_FOLD]);;

let TR_BATCHER_LOGBOOK_SUCC = prove
 (`!(le:A->A->bool) b x t.
        tr_batcher_logbook le b x (SUC t) =
        tr_batcher_advance le (tr_batcher_logbook le b x t)
                           (EL t (tr_batcher_layers b))`,
  REWRITE_TAC[tr_batcher_logbook]);;
