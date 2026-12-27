(* ========================================================================= *)
(* Mask box geometry, conclusion (Section 7 of the abc paper). For a word    *)
(* provided by ABC/abc_transport_box_word.ml, all its prefixes are           *)
(* controlled by ABC/abc_transport_box_dilation.ml; small offset moves       *)
(* therefore stay small after conjugation by any prefix and admit matching   *)
(* permutations (ABC/abc_transport_box_boundary.ml). This gives the geometry *)
(* needed for one step of box expansion, in five theorems:                   *)
(*                                                                           *)
(*   ABC_TRANSPORT_BOX_LENGTH_BOUND         the word length bound            *)
(*   ABC_TRANSPORT_BOX_LOG_CARD             the cardinality bound            *)
(*   ABC_TRANSPORT_BOX_MATCH_CENTRAL_FIELD  match with a central translate   *)
(*   ABC_TRANSPORT_BOX_MATCH_MUL_FIELD      match with a left translate      *)
(*   ABC_TRANSPORT_BOX_EXISTS_WORD_FIELD    words reaching each mask of the  *)
(*                                          larger box by elementary moves,  *)
(*                                          with matches at all prefixes     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No proposition packages the five facts: they are cited directly, in     *)
(*   ABC/abc_transport_expansion_path.ml, ABC/abc_assembly_assemble.ml and   *)
(*   ABC/abc_assembly_network_proof.ml.                                      *)
(* - Boxes and the word length are those of ABC/abc_transport_box_spec.ml.   *)
(*   The logarithm of a cardinal is lib_rlog; the word of                    *)
(*   ABC_TRANSPORT_BOX_EXISTS_WORD_FIELD is a function                       *)
(*   ww:num->num->num->int with all values in the group.                     *)
(* - The other theorems are lemmas: ABC_TRANSPORT_BOX_MASK_COST,             *)
(*   _BOUND_ELEM, _SIZE_LETTER, _BOUND_PREFIX, _NODE_MATCH, _LEAK_EQ,        *)
(*   _STEP_EQ, _SET_POW_MUL, _MATCH_CONG.                                    *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_box_boundary.ml";;
needs "ABC/abc_transport_box_spec.ml";;
needs "ABC/abc_transport_box_word.ml";;
needs "ABC/abc_transport_match.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_TRANSPORT_BOX_LENGTH_BOUND = prove
 (`!s. 1000 <= s ==> &(abc_transport_word_length s) <= exp(&s pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[abc_transport_word_length; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BUDGET_LENGTH THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

let ABC_TRANSPORT_BOX_BOUND_ELEM = prove
 (`!s L E rt t.
        &0 <= L /\ rt IN abc_decoder_root s /\
        abs(real_of_int t) <= exp(E + L)
        ==> abc_transport_box_aux_bound s
              (rmatrix_sub real_ring {i | i < s + 1} {i | i < s + 1}
                 (abc_transport_box_aux_dil s L
                    (abc_decoder_root_elem integer_ring s rt t))
                 (rmatrix_1 real_ring {i | i < s + 1}))
              E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_DIL_SUB THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_ROOT_ELEM_IN; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  X_GEN_TAC `q:num#num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ROOT_ENTRY_ELEM] THEN COND_CASES_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(E + L)` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_LADD] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; ABC_DECODER_ROOT_STEP_POS];
    REWRITE_TAC[INTEGER_RING; int_of_num_th; REAL_ABS_NUM; REAL_EXP_POS_LE]]);;

let ABC_TRANSPORT_BOX_LEAK_EQ = prove
 (`!s L. ~(s = 0) ==> --L / (&16 * &s) = --((L / (&8 * &s)) / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&s = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]);;

let ABC_TRANSPORT_BOX_MATCH_CENTRAL_FIELD = prove
 (`!s L y.
        1000 <= s /\ &s pow 4 <= L /\ abs(real_of_int y) <= exp(L / &2)
        ==> abc_transport_match (abc_transport_box s L) (\g. g)
              (\g. group_mul (abc_decoder_g s integer_ring)
                     (abc_decoder_central integer_ring s y) g)
              (exp(--L / (&16 * &s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_LEAK_EQ] THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_AUX_SCALES_OF_GE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`L / (&8 * &s)`,`d:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_L_NONNEG) THEN
  MATCH_MP_TAC ABC_TRANSPORT_MATCH_SYMM THEN
  REWRITE_TAC[ABC_TRANSPORT_BOX_FINITE] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_MATCH_LEFT THEN
  EXISTS_TAC `L:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_DECODER_CENTRAL_IN; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[abc_decoder_central] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_BOUND_ELEM THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_TOP_IN; REAL_LE_TRANS; REAL_EXP_MONO_LE]);;

let ABC_TRANSPORT_BOX_STEP_EQ = prove
 (`!s L. ~(s = 0) ==> (&1 + &1 / (&8 * &s)) * L = L + L / (&8 * &s)`,
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_BOX_MATCH_MUL_FIELD = prove
 (`!s L L' g.
        1000 <= s /\ &s pow 4 <= L /\ L' = (&1 + &1 / (&8 * &s)) * L /\
        g IN abc_transport_box s L
        ==> abc_transport_match (abc_transport_box s L')
              (\u. group_mul (abc_decoder_g s integer_ring) g u) (\u. u)
              (exp(--L / (&16 * &s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_LEAK_EQ; ABC_TRANSPORT_BOX_STEP_EQ] THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_AUX_SCALES_OF_GE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`L / (&8 * &s)`,`d:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_MATCH_LEFT THEN
  EXISTS_TAC `L:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_BOX_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:num`; `L:real`; `L + d:real`; `g:num->num->int`]
    ABC_TRANSPORT_BOX_BOUND_BOX_SUB) THEN
  ASM_SMT_TAC[]);;

let ABC_TRANSPORT_BOX_SET_POW_MUL = prove
 (`!(grp:G group) S a b.
        S SUBSET group_carrier grp
        ==> abc_transport_box_aux_set_pow grp
              (abc_transport_box_aux_set_pow grp S a) b =
            abc_transport_box_aux_set_pow grp S (a * b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[abc_transport_box_aux_set_pow;
    ABC_TRANSPORT_BOX_AUX_SET_POW_ADD]);;

let ABC_TRANSPORT_BOX_MASK_COST = prove
 (`!s L u.
        ~(s = 0) /\ u IN abc_transport_box s L
        ==> u IN abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
                   (abc_transport_box_aux_letters s (minimal n. exp L <= &n))
                   (abc_transport_word_length s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = minimal n. exp L <= &n` THEN
  MATCH_MP_TAC(SET_RULE `!t. (x:A) IN t /\ t SUBSET u ==> x IN u`) THEN
  EXISTS_TAC
   `abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
      (abc_transport_box_aux_letters s M)
      (8 EXP s * CARD(abc_decoder_root s))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM ABC_TRANSPORT_BOX_SET_POW_MUL;
                 ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET] THEN
    MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_MEM_POW_CARD_ROOT THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[ABC_TRANSPORT_BOX_SUBSET; SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`s:num`; `L:real`; `u:num->num->int`; `rt:num#num`]
      ABC_TRANSPORT_BOX_COORD_LT) THEN
    MP_TAC(SPECL [`s:num`; `L:real`; `u:num->num->int`; `rt:num#num`]
      ABC_TRANSPORT_BOX_ENTRY_VAL) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> SUBST1_TAC(SYM(MATCH_MP INT_OF_NUM_OF_INT
      (CONJUNCT1 th)))) THEN
    REWRITE_TAC[int_of_num_th] THEN DISCH_TAC THEN
    MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_ELEM_COST THEN
    ASM_SMT_TAC[ABC_DECODER_ROOT_STEP_LE; REAL_OF_NUM_LE; REAL_OF_NUM_POW;
      REAL_LT_IMP_LE; REAL_LTE_TRANS; REAL_EXP_N; REAL_POW_LE2;
      ABC_TRANSPORT_BOX_AUX_CEIL; REAL_EXP_POS_LT];
    MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_SET_POW_MONO THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET;
                 ABC_TRANSPORT_BOX_AUX_ONE_LETTERS] THEN
    ASM_SMT_TAC[abc_transport_word_length; LE_MULT2;
      ABC_TRANSPORT_BOX_ROOT_CARD_AUX]]);;

let ABC_TRANSPORT_BOX_SIZE_LETTER = prove
 (`!s L d (t:int).
        abc_transport_box_aux_scales s L d /\
        abs t <= &(minimal n. exp(L + d) <= &n)
        ==> abs(real_of_int t) <= exp(&1 + (L + d))`,
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SCALES_FACTS;
    ABC_TRANSPORT_BOX_AUX_CEIL_EXP_LE]);;

let ABC_TRANSPORT_BOX_BOUND_PREFIX = prove
 (`!s L d g.
        abc_transport_box_aux_scales s L d /\
        g IN abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
               (abc_transport_box_aux_letters s (minimal n. exp(L + d) <= &n))
               (abc_transport_word_length s)
        ==> abc_transport_box_aux_bound s (abc_transport_box_aux_dil s L g)
              (L / &4)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_L_NONNEG) THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_POW THEN
  MAP_EVERY EXISTS_TAC
   [`d:real`;
    `abc_transport_box_aux_letters s (minimal n. exp(L + d) <= &n)`;
    `abc_transport_word_length s`] THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ABC_TRANSPORT_BOX_LENGTH_BOUND]] THEN
  X_GEN_TAC `x:num->num->int` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_OF_SUB THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  UNDISCH_TAC
   `x IN abc_transport_box_aux_letters s (minimal n. exp(L + d) <= &n)` THEN
  REWRITE_TAC[abc_transport_box_aux_letters; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `t:int`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[abc_decoder_simple] THEN
  MATCH_MP_TAC ABC_TRANSPORT_BOX_BOUND_ELEM THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_SIMPLE_IN; ABC_TRANSPORT_BOX_SIZE_LETTER]);;

let ABC_TRANSPORT_BOX_MATCH_CONG = prove
 (`!(s:I->bool) (x:I->G) y x' y' l.
        (!i. i IN s ==> x' i = x i /\ y' i = y i) /\
        abc_transport_match s x y l
        ==> abc_transport_match s x' y' l`,
  REWRITE_TAC[abc_transport_match] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `e:I->I` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{i:I | i IN s /\ ~((x':I->G) i = (y':I->G) ((e:I->I) i))} =
    {i | i IN s /\ ~((x:I->G) i = (y:I->G) (e i))}`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[PERMUTES_IN_IMAGE]);;

let ABC_TRANSPORT_BOX_NODE_MATCH = prove
 (`!s L d g i j.
        abc_transport_box_aux_scales s L d /\
        g IN abc_transport_box_aux_set_pow (abc_decoder_g s integer_ring)
               (abc_transport_box_aux_letters s (minimal n. exp(L + d) <= &n))
               (abc_transport_word_length s) /\
        i < s /\ abs(real_of_int j) <= exp(L / &4)
        ==> abc_transport_match (abc_transport_box s L)
              (\x. group_mul (abc_decoder_g s integer_ring) x g)
              (\x. group_mul (abc_decoder_g s integer_ring)
                     (group_mul (abc_decoder_g s integer_ring) x g)
                     (abc_decoder_simple integer_ring s i j))
              (exp(--(d / &2)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_L_NONNEG) THEN
  SUBGOAL_THEN
   `g IN group_carrier(abc_decoder_g s integer_ring) /\
    group_inv (abc_decoder_g s integer_ring) g IN
    group_carrier(abc_decoder_g s integer_ring) /\
    abc_decoder_simple integer_ring s i j IN
    group_carrier(abc_decoder_g s integer_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET;
     ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET; GROUP_INV; ABC_DECODER_SIMPLE_IN;
     INTEGER_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`s:num`; `L:real`; `d:real`; `L:real`;
    `group_mul (abc_decoder_g s integer_ring)
       (group_mul (abc_decoder_g s integer_ring) g
          (abc_decoder_simple integer_ring s i j))
       (group_inv (abc_decoder_g s integer_ring) g)`]
   ABC_TRANSPORT_BOX_MATCH_RIGHT) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_BOX_AUX_BOUND_CONJ THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[abc_decoder_simple] THEN
      MATCH_MP_TAC ABC_TRANSPORT_BOX_BOUND_ELEM THEN
      ASM_SIMP_TAC[ABC_DECODER_ROOT_SIMPLE_IN;
        REAL_ARITH `(--L + L / &4) + L = L / &4`];
      ASM_MESON_TAC[ABC_TRANSPORT_BOX_BOUND_PREFIX];
      MATCH_MP_TAC ABC_TRANSPORT_BOX_BOUND_PREFIX THEN
      EXISTS_TAC `d:real` THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_INV_LETTERS_POW]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJ (SPEC_ALL ABC_TRANSPORT_BOX_FINITE)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_TRANSPORT_MATCH_SYMM) THEN
  DISCH_THEN(MP_TAC o CONJ (SPEC_ALL ABC_TRANSPORT_BOX_FINITE)) THEN
  DISCH_THEN(MP_TAC o
    ISPEC `\u. group_mul (abc_decoder_g s integer_ring) u g` o
    MATCH_MP ABC_TRANSPORT_MATCH_MAP) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_MATCH_CONG; ABC_TRANSPORT_BOX_SUBSET;
    GROUP_MUL_ASSOC; GROUP_MUL; GROUP_MUL_LINV;
    GROUP_MUL_RID]);;

let ABC_TRANSPORT_BOX_EXISTS_WORD_FIELD = prove
 (`!s L L' u.
        1000 <= s /\ &s pow 4 <= L /\ L' = (&1 + &1 / (&8 * &s)) * L /\
        u IN abc_transport_box s L'
        ==> ?ww. (!k. ww k IN group_carrier(abc_decoder_g s integer_ring)) /\
                 ww 0 = group_id(abc_decoder_g s integer_ring) /\
                 ww (abc_transport_word_length s) = u /\
                 (!k. ?i t. i < s /\ abs(real_of_int t) <= exp(&2 * L) /\
                            ww (k + 1) =
                            group_mul (abc_decoder_g s integer_ring) (ww k)
                              (abc_decoder_simple integer_ring s i t)) /\
                 (!k i j.
                    i < s /\ abs(real_of_int j) <= exp(L / &4)
                    ==> abc_transport_match (abc_transport_box s L)
                          (\g. group_mul (abc_decoder_g s integer_ring) g
                                 (ww k))
                          (\g. group_mul (abc_decoder_g s integer_ring)
                                 (group_mul (abc_decoder_g s integer_ring) g
                                    (ww k))
                                 (abc_decoder_simple integer_ring s i j))
                          (exp(--L / (&16 * &s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_THEN `L' = (&1 + &1 / (&8 * &s)) * L` SUBST_ALL_TAC THEN
  UNDISCH_TAC `u IN abc_transport_box s ((&1 + &1 / (&8 * &s)) * L)` THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_LEAK_EQ; ABC_TRANSPORT_BOX_STEP_EQ] THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_AUX_SCALES_OF_GE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`L / (&8 * &s)`,`d:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_L_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABC_TRANSPORT_BOX_AUX_SCALES_GAP_SIZE) THEN
  MP_TAC(SPECL [`s:num`; `L + d:real`; `u:num->num->int`]
    ABC_TRANSPORT_BOX_MASK_COST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`abc_decoder_g s integer_ring`;
                 `abc_transport_box_aux_letters s
                    (minimal n. exp(L + d) <= &n)`;
                 `u:num->num->int`; `abc_transport_word_length s`]
         ABC_TRANSPORT_BOX_AUX_PREFIXES) THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET;
               ABC_TRANSPORT_BOX_AUX_ONE_LETTERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ww:num->num->num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ww:num->num->num->int` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_BOX_AUX_SET_POW_SUBSET;
     ABC_TRANSPORT_BOX_AUX_LETTERS_SUBSET];
    X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `z:num->num->int` STRIP_ASSUME_TAC o
      SPEC `k:num`) THEN
    UNDISCH_TAC
     `z IN abc_transport_box_aux_letters s (minimal n. exp(L + d) <= &n)` THEN
    REWRITE_TAC[abc_transport_box_aux_letters; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; ABC_TRANSPORT_BOX_SIZE_LETTER;
      REAL_EXP_MONO_LE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_BOX_NODE_MATCH THEN
    ASM_REWRITE_TAC[]]);;

let ABC_TRANSPORT_BOX_LOG_CARD = prove
 (`!s L. 1000 <= s /\ &s pow 4 <= L
         ==> lib_rlog(&(CARD(abc_transport_box s L))) <=
             (&4 * &s pow 3) * L`,
  MESON_TAC[ABC_TRANSPORT_BOX_CARD_BOUND;
            ABC_TRANSPORT_BOX_AUX_SCALES_OF_GE]);;
