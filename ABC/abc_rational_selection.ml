(* ========================================================================= *)
(* Choosing simultaneous targets: a long list keeps a long sublist with a    *)
(* constant pattern (pigeonhole, ABC_RATIONAL_CONST_SUBLIST), and for a      *)
(* spaced list of triples and any invertible coordinate changes, the target  *)
(* lemma keeps a sublist of n labels that are target-ready                   *)
(* (abc_rational_param_ready) at arbitrarily large primes, the exclusions    *)
(* bound counting the bad base ratios (ABC_RATIONAL_PARAM_SELECT_TARGETS).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - ABC_RATIONAL_CONST_SUBLIST: the sublist is given by e:num->num,         *)
(*   strictly increasing on the i < n with e i < m; the list is f:num->X     *)
(*   with values in a FINITE nonempty set A:X->bool for i < m; the constant  *)
(*   value a lies in A.                                                      *)
(* - Target-ready at a prime p is abc_rational_param_ready P p c t, for a    *)
(*   family c:num->num->num->num->int of 2 x 2 matrices of Witt vectors      *)
(*   (direction, row, column; the entries are Witt vectors of                *)
(*   abc_witt_w p s (integer_mod_ring p)); abc_vanishing_target_good, the    *)
(*   matrix conventions and vectors as in ABC/abc_vanishing_statement.ml and *)
(*   ABC/abc_count_statement.ml (products rmatrix_mul and the identity       *)
(*   rmatrix_1 of Library/rmatrix.ml over the i < 2). The casts of           *)
(*   abc_rational_triple_a t and abc_rational_triple_b t into the Witt ring  *)
(*   are ring_of_num.                                                        *)
(* - The target lemma is not a hypothesis: the proof of                      *)
(*   ABC_RATIONAL_PARAM_SELECT_TARGETS cites the theorem                     *)
(*   ABC_VANISHING_TARGET_OF_AUX_BAD (the file also needs                    *)
(*   ABC/abc_vanishing_target.ml) at the index type num and the field type   *)
(*   int. The coordinate changes are c:num->num->num->num->num->int (prime   *)
(*   first); that their entries are Witt vectors and that they are           *)
(*   invertible are hypotheses for prime p.                                  *)
(* - The primes are odd: prime p /\ ~(p = 2) (the Witt ring is encoded for   *)
(*   odd primes), in the hypotheses on c and in the conclusion.              *)
(* - Variables: the parameter T is Td (T is a HOL constant).                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_list_aux.ml";;
needs "ABC/abc_vanishing_statement.ml";;
needs "ABC/abc_vanishing_target.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_SELECTION_ENUM = prove
 (`!(s:num->bool) n.
        FINITE s /\ n <= CARD s
        ==> ?e. (!i j. i < j /\ j < n ==> e i < e j) /\
                (!i. i < n ==> e i IN s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `s:num->bool` CHOOSE_SUBSET) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `(<=):num->num->bool` TOPOLOGICAL_SORT) THEN
  REWRITE_TAC[LE_ANTISYM; LE_TRANS] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `u:num->bool`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. (f:num->num) (i + 1)` THEN ASM_SMT_TAC[IN_NUMSEG; FUN_IN_IMAGE]);;

let ABC_RATIONAL_CONST_SUBLIST = prove
 (`!(A:X->bool) m n (f:num->X).
        FINITE A /\ ~(A = {}) /\ (!i. i < m ==> f i IN A) /\ CARD A * n <= m
        ==> ?e a. (!i j. i < j /\ j < n ==> e i < e j) /\
                  (!i. i < n ==> e i < m) /\
                  a IN A /\ (!i. i < n ==> f (e i) = a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a:X. a IN A /\ n <= CARD {i | i < m /\ (f:num->X) i = a}`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[LE_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NOT_LT; MESON[] `(?a:X. P a /\ ~Q a) <=> ~(!a. P a ==> Q a)`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `CARD(UNIONS {{i | i < m /\ (f:num->X) i = a} | a IN A}) <=
      CARD(A:X->bool) * (n - 1)`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
      X_GEN_TAC `a:X` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `UNIONS {{i | i < m /\ (f:num->X) i = a} | a IN A} = {i | i < m}`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CARD_NUMSEG_LT] THEN
    ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{i | i < m /\ (f:num->X) i = a}`; `n:num`]
    ABC_RATIONAL_SELECTION_ENUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < m}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let abc_rational_param_ready = new_definition
 `abc_rational_param_ready (P:real#num#num) (p:num)
                           (c:num->num->num->num->int) (t:num#num#num) <=>
    !Td. (abc_rational_param_s P EXP 6) divides Td
         ==> ?f. f IN ring_carrier(poly_ring (integer_mod_ring p)
                                     (abc_count_slot (abc_rational_param_s P))) /\
                 abc_vanishing_target_good p (abc_rational_param_s P)
                   (integer_mod_ring p) (abc_rational_param_eps P)
                   (&Td * &p pow (abc_rational_param_s P - 1)) {l | l < 3} c f /\
                 ~(abc_witt_waeval (integer_mod_ring p,integer_mod_ring p) I
                     (abc_count_vec2
                        (ring_of_num (abc_witt_w p (abc_rational_param_s P)
                                                 (integer_mod_ring p))
                                     (abc_rational_triple_a t))
                        (ring_of_num (abc_witt_w p (abc_rational_param_s P)
                                                 (integer_mod_ring p))
                                     (abc_rational_triple_b t)))
                     f =
                   ring_0 (integer_mod_ring p))`;;

let ABC_RATIONAL_SELECTION_DIV_EQ = prove
 (`!r x y x' y':A.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        x' IN ring_carrier r /\ y' IN ring_carrier r /\
        ~(y = ring_0 r) /\ ~(y' = ring_0 r) /\
        ring_div r x y = ring_div r x' y'
        ==> ring_mul r x y' = ring_mul r x' y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r y (ring_inv r y) = ring_1 r /\
                ring_mul r y' (ring_inv r y') = ring_1 r:A`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv r y IN ring_carrier r /\ ring_inv r y' IN ring_carrier r:A->bool`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  UNDISCH_TAC `ring_div r x y = ring_div r x' (y':A)` THEN
  REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_mul r x (ring_inv r y)) (ring_mul r y y'):A` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_mul r y (ring_inv r y) = ring_1 r:A` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC;
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul r y' (ring_inv r y') = ring_1 r:A` THEN
    REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC]);;

let ABC_RATIONAL_SELECTION_HEIGHT_EQ = prove
 (`!x y. abc_rational_triple x /\ abc_rational_triple y /\
         abc_rational_triple_a x * abc_rational_triple_b y =
         abc_rational_triple_a y * abc_rational_triple_b x
         ==> abc_rational_triple_h x = abc_rational_triple_h y`,
  REWRITE_TAC[abc_rational_triple; abc_rational_triple_h] THEN
  REPEAT GEN_TAC THEN
  SPEC_TAC(`abc_rational_triple_c y`,`c':num`) THEN
  SPEC_TAC(`abc_rational_triple_b y`,`b':num`) THEN
  SPEC_TAC(`abc_rational_triple_a y`,`a':num`) THEN
  SPEC_TAC(`abc_rational_triple_c x`,`c:num`) THEN
  SPEC_TAC(`abc_rational_triple_b x`,`b:num`) THEN
  SPEC_TAC(`abc_rational_triple_a x`,`a:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a:num = a'` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `coprime(a:num,b)` THEN UNDISCH_TAC `a * b' = a' * (b:num)` THEN
      NUMBER_TAC;
      UNDISCH_TAC `coprime(a':num,b')` THEN UNDISCH_TAC `a * b' = a' * (b:num)` THEN
      NUMBER_TAC];
    ALL_TAC] THEN
  ASM_SMT_TAC[EQ_MULT_LCANCEL]);;

let ABC_RATIONAL_SELECTION_PIGEON = prove
 (`!(E:A->bool) (Q:A->num->bool).
        FINITE E /\ (!N. ?p e. N <= p /\ e IN E /\ Q e p)
        ==> ?e. e IN E /\ !N. ?p. N <= p /\ Q e p`,
  REPEAT STRIP_TAC THEN
  REFUTE_THEN(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
                                    NOT_FORALL_THM]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?Nf:A->num. !e. e IN E ==> !p. ~(Nf e <= p /\ Q e p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (Nf:A->num) E` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let ABC_RATIONAL_PARAM_SELECT_TARGETS = prove
 (`!P n (t:num->num#num#num) (c:num->num->num->num->num->int).
        abc_rational_param P /\
        (!i. i < n + abc_rational_param_exclusions P
             ==> abc_rational_triple (t i)) /\
        abc_rational_param_spaced P (n + abc_rational_param_exclusions P) t /\
        (!p l a b. prime p /\ ~(p = 2) /\ l < 3 /\ a < 2 /\ b < 2
                   ==> c p l a b IN
                       ring_carrier(abc_witt_w p (abc_rational_param_s P)
                                               (integer_mod_ring p))) /\
        (!p l. prime p /\ ~(p = 2) /\ l < 3
               ==> ?d. (!a b. a < 2 /\ b < 2
                              ==> d a b IN
                                  ring_carrier(abc_witt_w p
                                                 (abc_rational_param_s P)
                                                 (integer_mod_ring p))) /\
                       rmatrix_mul (abc_witt_w p (abc_rational_param_s P)
                                               (integer_mod_ring p))
                         {j | j < 2} {j | j < 2} {j | j < 2} (c p l) d =
                       rmatrix_1 (abc_witt_w p (abc_rational_param_s P)
                                             (integer_mod_ring p))
                         {j | j < 2})
        ==> ?e. (!i j. i < j /\ j < n ==> e i < e j) /\
                (!i. i < n ==> e i < n + abc_rational_param_exclusions P) /\
                !N1. ?p. N1 <= p /\ prime p /\ ~(p = 2) /\
                         !i. i < n
                             ==> abc_rational_param_ready P p (c p) (t (e i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABC_RATIONAL_PARAM_SPACED_STRICT_MONO o
    CONJ (ASSUME `abc_rational_param P`) o
    CONJ (ASSUME `!i. i < n + abc_rational_param_exclusions P
                      ==> abc_rational_triple ((t:num->num#num#num) i)`)) THEN
  DISCH_TAC THEN
  MP_TAC(INST_TYPE [`:num`,`:I`; `:int`,`:K`]
    ABC_VANISHING_TARGET_OF_AUX_BAD) THEN
  DISCH_THEN(MP_TAC o SPECL [`abc_rational_param_s P`;
                             `abc_rational_param_s P EXP 6`;
                             `abc_rational_param_eps P`; `{l:num | l < 3}`]) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `&10 pow 10 <= &(abc_rational_param_s P) /\
      &10 pow 6 <= abc_rational_param_eps P * &(abc_rational_param_s P)`
    MP_TAC THENL
     [ASM_SIMP_TAC[ABC_RATIONAL_PARAM_S_LOWER; ABC_RATIONAL_PARAM_S_MUL];
      ALL_TAC] THEN
    MP_TAC(ASSUME `abc_rational_param P`) THEN REWRITE_TAC[abc_rational_param] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `&(abc_rational_param_s P)` LIB_RLOG_POS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
SUBGOAL_THEN
       `&1000000 * &(abc_rational_param_s P) pow 5 <=
        (abc_rational_param_eps P * &(abc_rational_param_s P)) *
        &(abc_rational_param_s P) pow 5`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `&(abc_rational_param_s P) pow 1 <= &(abc_rational_param_s P) pow 5`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_POW_MONO];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `P0:num`)] THEN
  ABBREV_TAC `m = n + abc_rational_param_exclusions P` THEN
  MP_TAC(ISPECL
   [`{e:num->num | ((!i. i IN {i:num | i < n} ==> e i IN {j:num | j < m}) /\
                    (!i. ~(i IN {i:num | i < n}) ==> e i = 0)) /\
                   (!i j. i < j /\ j < n ==> e i < e j)}`;
    `\(e:num->num) p. prime p /\ ~(p = 2) /\
                      !i. i < n ==> abc_rational_param_ready P p (c p) (t (e i))`]
   ABC_RATIONAL_SELECTION_PIGEON) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{e:num->num | (!i. i IN {i:num | i < n} ==> e i IN {j:num | j < m}) /\
                               (!i. ~(i IN {i:num | i < n}) ==> e i = 0)}` THEN
      SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT] THEN SET_TAC[];
      ALL_TAC];
    ASM_SMT_TAC[]] THEN
  X_GEN_TAC `N:num` THEN
  MP_TAC(ISPEC
   `IMAGE (\x. abc_rational_triple_a ((t:num->num#num#num) (FST x)) *
               abc_rational_triple_b (t (SND x)) +
               abc_rational_triple_b (t (FST x)))
          ({i:num | i < m} CROSS {j:num | j < m})` num_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
           FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B0:num`) THEN
  MP_TAC(SPEC `N + P0 + B0 + 2` EUCLID) THEN REWRITE_TAC[GT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 2) /\ ~(p = 0) /\ 0 < p` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (let tm = `P0:num` in fun th ->
    can (find_term ((=) tm)) (concl th) && is_forall (concl th))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`integer_mod_ring p`;
                             `(c:num->num->num->num->num->int) p`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[INTEGER_MOD_RING_CHAR; FINITE_FIELD_IMP_PERFECT;
     FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    DISCH_THEN(X_CHOOSE_THEN `S:int->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!x. ring_of_num (abc_witt_w p (abc_rational_param_s P) (integer_mod_ring p))
                    x 0 = &x rem &p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_BASE; RING_HOMOMORPHISM_RING_OF_NUM; INTEGER_MOD_RING_OF_NUM;
      ABC_RATIONAL_PARAM_S_LOWER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < m ==> abc_rational_triple_a (t i) < p /\
                  0 < abc_rational_triple_b ((t:num->num#num#num) i) /\
                  abc_rational_triple_b (t i) < p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `i:num`] o check (can (find_term ((=) `B0:num`)) o
      concl)) THEN
    ASM_SMT_TAC[abc_rational_triple];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x < p ==> ring_of_num (abc_witt_w p (abc_rational_param_s P)
                                (integer_mod_ring p)) x 0 = &x`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  ABBREV_TAC
   `R = \i. ring_div (integer_mod_ring p)
              (&(abc_rational_triple_a ((t:num->num#num#num) i)))
              (&(abc_rational_triple_b (t i)))` THEN
  SUBGOAL_THEN `!i j. i < m /\ j < m /\ (R:num->int) i = R j ==> i = j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `abc_rational_triple_a ((t:num->num#num#num) i) * abc_rational_triple_b (t j) =
      abc_rational_triple_a (t j) * abc_rational_triple_b (t i)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_ring p`;
                     `&(abc_rational_triple_a ((t:num->num#num#num) i)):int`;
                     `&(abc_rational_triple_b ((t:num->num#num#num) i)):int`;
                     `&(abc_rational_triple_a ((t:num->num#num#num) j)):int`;
                     `&(abc_rational_triple_b ((t:num->num#num#num) j)):int`]
        ABC_RATIONAL_SELECTION_DIV_EQ) THEN
      UNDISCH_TAC `(R:num->int) i = R j` THEN EXPAND_TAC "R" THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING; IN_ELIM_THM;
                   INT_POS; INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN
      ASM_SMT_TAC[INT_OF_NUM_MUL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(t:num->num#num#num) i`; `(t:num->num#num#num) j`]
      ABC_RATIONAL_SELECTION_HEIGHT_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (let tm = `abc_rational_triple_h` in fun th ->
      can (find_term ((=) tm)) (concl th) &&
      is_forall (concl th))) THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`i:num`; `j:num`] th) THEN
                         MP_TAC(SPECL [`j:num`; `i:num`] th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM(fun inj ->
  SUBGOAL_THEN `n <= CARD {i | i < m /\ ~((R:num->int) i IN S)}` ASSUME_TAC THENL
   [SUBGOAL_THEN `CARD {i | i < m /\ (R:num->int) i IN S} <= CARD(S:int->bool)`
    ASSUME_TAC THENL
     [TRANS_TAC LE_TRANS `CARD(IMAGE (R:num->int) {i | i < m /\ R i IN S})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
         [ASM_SMT_TAC[inj];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < m}` THEN
          REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
        MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD {i | i < m /\ ~((R:num->int) i IN S)} +
      CARD {i | i < m /\ R i IN S} = m`
    MP_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV) [GSYM CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC CARD_UNION_EQ THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[abc_vanishing_z_bad; abc_rational_param_exclusions];
    ALL_TAC]) THEN
  MP_TAC(ISPECL [`{i | i < m /\ ~((R:num->int) i IN S)}`; `n:num`]
    ABC_RATIONAL_SELECTION_ENUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:num | i < m}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e0:num->num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `p:num` THEN EXISTS_TAC `\i. if i < n then (e0:num->num) i else 0` THEN
  ASM_SMT_TAC[abc_rational_param_ready; RING_OF_NUM; INTEGER_MOD_RING]);;
