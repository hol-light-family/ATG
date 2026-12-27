(* ========================================================================= *)
(* Efficient words for larger masks. A unitriangular element is a product of *)
(* one transvection per root, with parameter the corresponding entry (rows   *)
(* in descending order; ABC_TRANSPORT_BOX_AUX_MEM_POW_CARD_ROOT); a          *)
(* transvection at a root of height w with parameter in [0, M^w] is a word   *)
(* of length 8^w (padding allowed) in simple-root transvections with         *)
(* parameter in [-M, M], by recursion on the base-M quotient and remainder   *)
(* and two commutators (ABC_TRANSPORT_BOX_AUX_ELEM_COST). Word lengths are   *)
(* controlled by powers of sets.                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The group abc_decoder_g s r, roots, entries, the transvections          *)
(*   abc_decoder_root_elem and simple moves are those of                     *)
(*   ABC/abc_decoder_group_defs.ml and ABC/abc_decoder_root.ml (with         *)
(*   abc_decoder_root_mid rt, abc_decoder_root_left rt k,                    *)
(*   abc_decoder_root_right rt k). The typing is explicit: masks in the      *)
(*   group carrier, roots in abc_decoder_root s, k in abc_decoder_root_mid   *)
(*   rt, parameters in ring_carrier r, i < s for the simple move at i,       *)
(*   ~(s = 0) where it is needed.                                            *)
(* - The pointwise powers of a set of masks are                              *)
(*   abc_transport_box_aux_set_pow of ABC/abc_transport_box_arithmetic.ml,   *)
(*   which is loaded for this reason.                                        *)
(* - The simple-root letters of size at most M are                           *)
(*   abc_transport_box_aux_letters s M, with abs t <= &M.                    *)
(* - ABC_TRANSPORT_BOX_AUX_PREFIXES is stated for a group and a set S of     *)
(*   group elements (all uses are in abc_decoder_g s integer_ring); the      *)
(*   sequence of the prefix products is ww.                                  *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_box_arithmetic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Commutators of transvections, one transvection per root.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_BOX_AUX_G_EXT = prove
 (`!(r:A ring) s x y.
        x IN group_carrier(abc_decoder_g s r) /\
        y IN group_carrier(abc_decoder_g s r) /\
        (!i j. i < s + 1 /\ j < s + 1 ==> x i j = y i j)
        ==> x = y`,
  ASM_SMT_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT]);;

let ABC_TRANSPORT_BOX_AUX_G_ENTRY_IN = prove
 (`!(r:A ring) s M i j.
        M IN group_carrier(abc_decoder_g s r) /\ i < s + 1 /\ j < s + 1
        ==> M i j IN ring_carrier r`,
  ASM_SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP;
    oai_linear_algebra_unitriangular; IN_ELIM_THM; IN_RMATRIX]);;

let ABC_TRANSPORT_BOX_AUX_MUL_ELEM_APPLY = prove
 (`!(r:A ring) s rt x M i j.
        rt IN abc_decoder_root s /\ x IN ring_carrier r /\
        M IN group_carrier(abc_decoder_g s r) /\ i < s + 1 /\ j < s + 1
        ==> group_mul (abc_decoder_g s r) M
              (abc_decoder_root_elem r s rt x) i j =
            if j = SND rt
            then ring_add r (M i j) (ring_mul r (M i (FST rt)) x)
            else M i j`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:num`; `a:num`; `b:num`; `x:A`; `M:num->num->A`;
    `i:num`; `j:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. p < s + 1 /\ q < s + 1
          ==> (M:num->num->A) p q IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_BOX_AUX_G_ENTRY_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `b < s + 1 /\ a < s + 1 /\ ~(a = b)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MUL_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) {k | k < s + 1}
      (\k. ring_add r (if k = j then (M:num->num->A) i j else ring_0 r)
             (if k = a then (if j = b then ring_mul r (M i a) x
                             else ring_0 r)
              else ring_0 r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[ABC_DECODER_ROOT_MAT_ELEM;
     RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO;
     RING_ADD_RZERO; RING_0; RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_CASES_TAC `j:num = b` THEN
  ASM_SIMP_TAC[RING_MUL; RING_0; RING_ADD_RZERO]);;

let ABC_TRANSPORT_BOX_AUX_ELEM_COMMUTATOR = prove
 (`!(r:A ring) s rt k x y.
        rt IN abc_decoder_root s /\ k IN abc_decoder_root_mid rt /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> group_mul (abc_decoder_g s r)
              (group_mul (abc_decoder_g s r)
                 (group_mul (abc_decoder_g s r)
                    (abc_decoder_root_elem r s (abc_decoder_root_left rt k) x)
                    (abc_decoder_root_elem r s (abc_decoder_root_right rt k)
                       y))
                 (group_inv (abc_decoder_g s r)
                    (abc_decoder_root_elem r s (abc_decoder_root_left rt k)
                       x)))
              (group_inv (abc_decoder_g s r)
                 (abc_decoder_root_elem r s (abc_decoder_root_right rt k) y)) =
            abc_decoder_root_elem r s rt (ring_mul r x y)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:num`; `a:num`; `b:num`; `k:num`; `x:A`; `y:A`] THEN
  REWRITE_TAC[abc_decoder_root_mid; abc_decoder_root_left;
              abc_decoder_root_right; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(a,k) IN abc_decoder_root s /\ (k,b) IN abc_decoder_root s /\
    (a,b) IN abc_decoder_root s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_ABC_DECODER_ROOT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `a < s + 1 /\ k < s + 1 /\ b < s + 1 /\
    ~(a = k) /\ ~(k = a) /\ ~(k = b) /\ ~(b = k) /\ ~(a = b) /\ ~(b = a)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABC_DECODER_ROOT_ELEM_NEG] THEN
  ABBREV_TAC `A = abc_decoder_root_elem (r:A ring) s (a,k) x` THEN
  ABBREV_TAC `B = abc_decoder_root_elem (r:A ring) s (k,b) y` THEN
  ABBREV_TAC `A' = abc_decoder_root_elem (r:A ring) s (a,k) (ring_neg r x)`
    THEN
  ABBREV_TAC `B' = abc_decoder_root_elem (r:A ring) s (k,b) (ring_neg r y)`
    THEN
  SUBGOAL_THEN
   `A IN group_carrier(abc_decoder_g s (r:A ring)) /\
    B IN group_carrier(abc_decoder_g s r) /\
    A' IN group_carrier(abc_decoder_g s r) /\
    B' IN group_carrier(abc_decoder_g s r) /\
    abc_decoder_root_elem r s (a,b) (ring_mul r x y) IN
    group_carrier(abc_decoder_g s r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ROOT_ELEM_IN; RING_NEG; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_G_EXT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:num`] THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXPAND_TAC ["B'"; "A'"; "B"] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_MUL_ELEM_APPLY; RING_NEG; GROUP_MUL] THEN
  EXPAND_TAC "A" THEN ASM_SMT_TAC[ABC_DECODER_ROOT_MAT_ELEM; RING_MUL_LID;
    RING_MUL_LZERO; RING_ADD_LZERO;
    RING_ADD_RZERO; RING_ADD_RNEG; RING_NEG; RING_MUL; RING_0; RING_1]);;

let ABC_TRANSPORT_BOX_AUX_IN_SETMUL = prove
 (`!(grp:G group) A B x y.
        x IN A /\ y IN B ==> group_mul grp x y IN group_setmul grp A B`,
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN MESON_TAC[]);;

let ABC_TRANSPORT_BOX_AUX_PART_INSERT = prove
 (`!(r:A ring) s g q t.
        g IN group_carrier(abc_decoder_g s r) /\ q IN abc_decoder_root s /\
        t SUBSET abc_decoder_root s /\ ~(q IN t) /\
        (!p. p IN t ==> FST p <= FST q)
        ==> abc_decoder_g_of_entry r s
              (\rt. if rt IN q INSERT t then abc_decoder_entry g rt
                    else ring_0 r) =
            group_mul (abc_decoder_g s r)
              (abc_decoder_root_elem r s q (abc_decoder_entry g q))
              (abc_decoder_g_of_entry r s
                 (\rt. if rt IN t then abc_decoder_entry g rt
                       else ring_0 r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!rt. rt IN abc_decoder_root s
         ==> abc_decoder_entry g rt IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_DECODER_ENTRY_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. abc_decoder_g_of_entry r s
          (\rt. if rt IN u then abc_decoder_entry g rt else ring_0 r) IN
        group_carrier(abc_decoder_g s (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_G_OF_ENTRY_IN; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `s:num`] THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_DECODER_ROOT_ELEM_IN] THEN
  X_GEN_TAC `p:num#num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_OF_ENTRY; ABC_DECODER_ENTRY_MUL;
    ABC_DECODER_ROOT_ELEM_IN] THEN
  SUBGOAL_THEN
   `ring_sum r (abc_decoder_root_mid p)
      (\k. ring_mul r
             (abc_decoder_entry
                (abc_decoder_root_elem r s q (abc_decoder_entry g q))
                (abc_decoder_root_left p k))
             (abc_decoder_entry
                (abc_decoder_g_of_entry r s
                   (\rt. if rt IN t then abc_decoder_entry g rt
                         else ring_0 r))
                (abc_decoder_root_right p k))) =
    ring_0 (r:A ring)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[ABC_DECODER_ROOT_ENTRY_ELEM; ABC_DECODER_ENTRY_OF_ENTRY;
      ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN] THEN
    COND_CASES_TAC THENL
     [COND_CASES_TAC THENL
       [UNDISCH_THEN `!p:num#num. p IN t ==> FST p <= FST(q:num#num)`
         (MP_TAC o SPEC `abc_decoder_root_right p k`) THEN
        ASM_SIMP_TAC[ABC_DECODER_ROOT_RIGHT_I] THEN
        UNDISCH_TAC `k IN abc_decoder_root_mid p` THEN
        UNDISCH_TAC `q = abc_decoder_root_left p k` THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[ABC_DECODER_ROOT_LEFT_I; abc_decoder_root_mid;
                    IN_ELIM_THM] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO; ABC_DECODER_ROOT_LEFT_IN]];
      ASM_SMT_TAC[RING_MUL_LZERO; RING_0]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_ENTRY_ELEM; RING_ADD_RZERO; RING_0;
    RING_ADD_LZERO]);;

let ABC_TRANSPORT_BOX_AUX_MEM_POW_CARD_ROOT = prove
 (`!(r:A ring) s S g.
        g IN group_carrier(abc_decoder_g s r) /\
        (!rt. rt IN abc_decoder_root s
              ==> abc_decoder_root_elem r s rt (abc_decoder_entry g rt) IN S)
        ==> g IN abc_transport_box_aux_set_pow (abc_decoder_g s r) S
                   (CARD(abc_decoder_root s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n t. t SUBSET abc_decoder_root s /\ CARD t = n
          ==> abc_decoder_g_of_entry r s
                (\rt. if rt IN t then abc_decoder_entry g rt
                      else ring_0 (r:A ring)) IN
              abc_transport_box_aux_set_pow (abc_decoder_g s r) S n`
  MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `t:num#num->bool` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `FINITE (t:num#num->bool)` ASSUME_TAC THENL
      [ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_ROOT]; ALL_TAC])
    THENL
     [ASM_SMT_TAC[CARD_EQ_0; abc_transport_box_aux_set_pow;
        ABC_DECODER_ENTRY_EXT; ABC_DECODER_G_OF_ENTRY_IN; RING_0;
        GROUP_ID; ABC_DECODER_ENTRY_OF_ENTRY; ABC_DECODER_ENTRY_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?q. q IN t /\ !p. p IN t ==> FST p <= FST(q:num#num)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `\m. ?q. q IN t /\ FST(q:num#num) = m` num_MAX) THEN
      MATCH_MP_TAC(TAUT `(a <=> T) /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[CARD_CLAUSES; MEMBER_NOT_EMPTY];
          EXISTS_TAC `s:num` THEN ASM_SMT_TAC[IN_ABC_DECODER_ROOT]];
        REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t DELETE (q:num#num)`) THEN
    ASM_SIMP_TAC[CARD_DELETE; SUC_SUB1] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `t = (q:num#num) INSERT (t DELETE q)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABC_TRANSPORT_BOX_AUX_PART_INSERT o
      lhand o snd) THEN
    ASM_SMT_TAC[abc_transport_box_aux_set_pow;
      ABC_TRANSPORT_BOX_AUX_IN_SETMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_ENTRY_EXT; ABC_DECODER_G_OF_ENTRY_IN;
    ABC_DECODER_ENTRY_IN_CARRIER; ABC_DECODER_ENTRY_OF_ENTRY]);;

(* ------------------------------------------------------------------------- *)
(* Simple-root letters of size at most M.                                    *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_aux_letters = new_definition
 `abc_transport_box_aux_letters (s:num) (M:num) =
        {z | ?i t. i < s /\ abs t <= &M /\
                   z = abc_decoder_simple integer_ring s i t}`;;

let ABC_TRANSPORT_BOX_AUX_ONE_LETTERS = prove
 (`!s M. ~(s = 0)
         ==> group_id(abc_decoder_g s integer_ring) IN
             abc_transport_box_aux_letters s M`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_transport_box_aux_letters; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`0`; `&0:int`] THEN
  ASM_SMT_TAC[ABC_DECODER_SIMPLE_ZERO; INTEGER_RING]);;

let ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET = prove
 (`!(grp:G group) S n.
        S SUBSET group_carrier grp
        ==> abc_transport_box_aux_set_pow grp S n SUBSET group_carrier grp`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[abc_transport_box_aux_set_pow; GROUP_SETMUL; SING_SUBSET;
    GROUP_ID]);;

let ABC_TRANSPORT_BOX_AUX_SET_POW_ADD = prove
 (`!(grp:G group) S m n.
        S SUBSET group_carrier grp
        ==> group_setmul grp (abc_transport_box_aux_set_pow grp S m)
              (abc_transport_box_aux_set_pow grp S n) =
            abc_transport_box_aux_set_pow grp S (m + n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[abc_transport_box_aux_set_pow; GROUP_SETMUL_LID;
    ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET; GROUP_SETMUL_ASSOC]);;

let ABC_TRANSPORT_BOX_AUX_SET_POW_ONE = prove
 (`!(grp:G group) S.
        S SUBSET group_carrier grp
        ==> abc_transport_box_aux_set_pow grp S 1 = S`,
  SIMP_TAC[num_CONV `1`; abc_transport_box_aux_set_pow; GROUP_SETMUL_RID]);;

let ABC_TRANSPORT_BOX_AUX_SET_POW_SUC_RIGHT = prove
 (`!(grp:G group) S n.
        S SUBSET group_carrier grp
        ==> abc_transport_box_aux_set_pow grp S (SUC n) =
            group_setmul grp (abc_transport_box_aux_set_pow grp S n) S`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SET_POW_ADD;
    ABC_TRANSPORT_BOX_AUX_SET_POW_ONE]);;

let ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET = prove
 (`!s M. abc_transport_box_aux_letters s M SUBSET
         group_carrier(abc_decoder_g s integer_ring)`,
  REWRITE_TAC[abc_transport_box_aux_letters; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ABC_DECODER_SIMPLE_IN; INTEGER_RING]);;

let ABC_TRANSPORT_BOX_AUX_INV_LETTERS_POW = prove
 (`!s M n z.
        z IN abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
               (abc_transport_box_aux_letters s M) n
        ==> group_inv (abc_decoder_g s integer_ring) z IN
            abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
              (abc_transport_box_aux_letters s M) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[abc_transport_box_aux_set_pow; IN_SING; GROUP_INV_ID];
    ALL_TAC] THEN
  X_GEN_TAC `z:num->num->int` THEN
  REWRITE_TAC[abc_transport_box_aux_set_pow] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[group_setmul; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->num->int` (X_CHOOSE_THEN
    `y:num->num->int` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2 abc_transport_box_aux_set_pow);
    ABC_TRANSPORT_BOX_AUX_SET_POW_SUC_RIGHT;
    ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET] THEN
  SUBGOAL_THEN
   `x IN group_carrier(abc_decoder_g s integer_ring) /\
    y IN group_carrier(abc_decoder_g s integer_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET;
     ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_IN_SETMUL THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `x IN abc_transport_box_aux_letters s M` THEN
  REWRITE_TAC[abc_transport_box_aux_letters; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `t:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `--t:int`] THEN
  ASM_SMT_TAC[ABC_DECODER_SIMPLE_NEG; INTEGER_RING]);;

(* A transvection of height at most w with parameter n <= M^step costs 8^w. *)

let ABC_TRANSPORT_BOX_AUX_SET_POW_ID = prove
 (`!(grp:G group) S n.
        S SUBSET group_carrier grp /\ group_id grp IN S
        ==> group_id grp IN abc_transport_box_aux_set_pow grp S n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[abc_transport_box_aux_set_pow; GROUP_MUL_LID;
    ABC_TRANSPORT_BOX_AUX_IN_SETMUL]);;

let ABC_TRANSPORT_BOX_AUX_SET_POW_MONO = prove
 (`!(grp:G group) S m n.
        S SUBSET group_carrier grp /\ group_id grp IN S /\ m <= n
        ==> abc_transport_box_aux_set_pow grp S m SUBSET
            abc_transport_box_aux_set_pow grp S n`,
  ASM_SMT_TAC[LE_EXISTS; ABC_TRANSPORT_BOX_AUX_SET_POW_ADD;
    GROUP_SETMUL_LID; ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET;
    GROUP_SETMUL_MONO; ABC_TRANSPORT_BOX_AUX_SET_POW_ID]);;

let ABC_TRANSPORT_BOX_AUX_COMM_COST = prove
 (`!s M m rt k x y.
        rt IN abc_decoder_root s /\ k IN abc_decoder_root_mid rt /\
        abc_decoder_root_elem integer_ring s (abc_decoder_root_left rt k) x IN
        abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
          (abc_transport_box_aux_letters s M) m /\
        abc_decoder_root_elem integer_ring s (abc_decoder_root_right rt k) y IN
        abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
          (abc_transport_box_aux_letters s M) m
        ==> abc_decoder_root_elem integer_ring s rt (x * y) IN
            abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
              (abc_transport_box_aux_letters s M) (4 * m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `s:num`; `rt:num#num`; `k:num`;
                 `x:int`; `y:int`] ABC_TRANSPORT_BOX_AUX_ELEM_COMMUTATOR) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ARITH_RULE `4 * m = ((m + m) + m) + m`;
    GSYM ABC_TRANSPORT_BOX_AUX_SET_POW_ADD;
    ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET] THEN
  REPEAT(MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_IN_SETMUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_INV_LETTERS_POW]);;

let ABC_TRANSPORT_BOX_AUX_ELEM_COST = prove
 (`!s M w rt n.
        ~(s = 0) /\ 0 < M /\ rt IN abc_decoder_root s /\
        abc_decoder_root_step rt <= w /\ n <= M EXP abc_decoder_root_step rt
        ==> abc_decoder_root_elem integer_ring s rt (&n) IN
            abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
              (abc_transport_box_aux_letters s M) (8 EXP w)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_ROOT_STEP_POS];
    ALL_TAC] THEN
  X_GEN_TAC `rt:num#num` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_DECODER_ROOT_STEP_POS) THEN
  SUBGOAL_THEN
   `abc_transport_box_aux_letters s M SUBSET
    abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
      (abc_transport_box_aux_letters s M) (8 EXP SUC w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SET_POW_MONO;
     ABC_TRANSPORT_BOX_AUX_SET_POW_ONE; ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET;
     ABC_TRANSPORT_BOX_AUX_ONE_LETTERS; EXP_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `abc_decoder_root_step rt = 1` THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[abc_transport_box_aux_letters; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_ABC_DECODER_ROOT; abc_decoder_root_step; abc_decoder_simple;
      abc_decoder_root_simple; EXP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND rt - 1 IN abc_decoder_root_mid rt /\
    abc_decoder_root_step (abc_decoder_root_right rt (SND rt - 1)) = 1 /\
    abc_decoder_root_step (abc_decoder_root_left rt (SND rt - 1)) + 1 =
    abc_decoder_root_step rt`
  MP_TAC THENL
   [UNDISCH_TAC `rt IN abc_decoder_root s` THEN
    UNDISCH_TAC `~(abc_decoder_root_step rt = 1)` THEN
    SPEC_TAC(`rt:num#num`,`rt:num#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_step;
                abc_decoder_root_mid; abc_decoder_root_left;
                abc_decoder_root_right; IN_ELIM_THM] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`SND(rt:num#num) - 1`,`k:num`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x <= M EXP abc_decoder_root_step (abc_decoder_root_left rt k) /\
          y <= M
          ==> abc_decoder_root_elem integer_ring s rt (&(x * y)) IN
              abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
                (abc_transport_box_aux_letters s M) (4 * 8 EXP w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_MUL; ABC_TRANSPORT_BOX_AUX_COMM_COST;
      ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN; EXP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&n:int = &((n DIV M) * M) + &(1 * (n MOD M))`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ; MULT_CLAUSES] THEN
    ASM_MESON_TAC[DIVISION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `s:num`; `rt:num#num`;
                 `&((n DIV M) * M):int`; `&(1 * (n MOD M)):int`]
         ABC_DECODER_ROOT_ELEM_ADD) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EXP; ARITH_RULE `8 * x = 4 * x + 4 * x`;
    GSYM ABC_TRANSPORT_BOX_AUX_SET_POW_ADD;
    ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_IN_SETMUL; DIV_MONO; EXP; DIV_MULT;
    EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Prefix products of a word (trailing identities allowed).                  *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_BOX_AUX_PREFIXES = prove
 (`!(grp:G group) S x n.
        S SUBSET group_carrier grp /\ group_id grp IN S /\
        x IN abc_transport_box_aux_set_pow grp S n
        ==> ?ww. ww 0 = group_id grp /\ ww n = x /\
                 (!k. ww k IN abc_transport_box_aux_set_pow grp S n) /\
                 (!k. ?z. z IN S /\ ww (k + 1) = group_mul grp (ww k) z)`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[abc_transport_box_aux_set_pow; IN_SING] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `\k:num. group_id grp:G` THEN
    ASM_SMT_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `x:G` THEN
  REWRITE_TAC[abc_transport_box_aux_set_pow] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `(x:G) IN group_setmul grp S (abc_transport_box_aux_set_pow grp S n)`
   (MP_TAC o REWRITE_RULE[group_setmul; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:G` (X_CHOOSE_THEN `b:G` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:G`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `FF:num->G` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\k. if k = 0 then group_id grp
                  else group_mul grp (a:G) ((FF:num->G) (k - 1))` THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_IN_SETMUL; GROUP_MUL_LID; GROUP_MUL_RID;
    GROUP_MUL_ASSOC;
      ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET]);;
