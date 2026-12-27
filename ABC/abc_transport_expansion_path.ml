(* ========================================================================= *)
(* Building the transport path (paper, section 7.4). For one step of the     *)
(* geometric grid, a word of simple-root moves reaches each mask u of the    *)
(* larger box; the lists are indexed by the larger and smaller box masks and *)
(* the Hermite samples. Following the word from each small mask g, the       *)
(* distribution at any prefix is insensitive (up to a small matching loss)   *)
(* to appending a short simple-root move, so at each letter the node offsets *)
(* required by the Hermite ride can be inserted and removed by matches.      *)
(* Finally the endpoints g u are matched to the larger box. Iterating with   *)
(* the budgets of the schedule proves box expansion                          *)
(* (ABC_TRANSPORT_EXPANSION_PROVED) from the box geometry and the Hermite    *)
(* move.                                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The word argument (abc_transport_expansion_lines,                       *)
(*   ABC_TRANSPORT_EXPANSION_LETTER, _WORD, _WORD_SHUTTLE) is stated for the *)
(*   rides of ABC/abc_transport_defs.ml: in abc_transport_expansion_lines s  *)
(*   P J node X h l the set J is the node index set, and                     *)
(*   ABC_TRANSPORT_EXPANSION_WORD_SHUTTLE concludes an                       *)
(*   abc_transport_shuttle. The height of the word is                        *)
(*   &(abc_transport_word_length s) times h; the height budgets are real.    *)
(* - The box geometry is not a hypothesis: its statements are theorems of    *)
(*   ABC/abc_transport_box_main.ml, which this file therefore also needs,    *)
(*   cited in the proofs (ABC_TRANSPORT_BOX_EXISTS_WORD_FIELD in             *)
(*   ABC_TRANSPORT_EXPANSION_WORD, ABC_TRANSPORT_BOX_MATCH_MUL_FIELD in      *)
(*   _WORD_SHUTTLE, ABC_TRANSPORT_BOX_LENGTH_BOUND in _STEP). The Hermite    *)
(*   move is not a hypothesis either: it is the theorem                      *)
(*   ABC_TRANSPORT_HERMITE_ESTABLISHED of ABC/abc_transport_hermite_main.ml, *)
(*   which this file also needs, cited in ABC_TRANSPORT_EXPANSION_STEP. The  *)
(*   rides need the validity of the packet system                            *)
(*   (ABC_TRANSPORT_RIDE_OF_MATCH and ABC_TRANSPORT_RIDE_TRANS of            *)
(*   ABC/abc_transport_ride.ml).                                             *)
(* - The strip error is abc_transport_expansion_strip (&s) X (its first      *)
(*   argument is real); the length parameter of the shuttle of               *)
(*   ABC_TRANSPORT_EXPANSION_WORD_SHUTTLE is the CARD of the product set of  *)
(*   the two boxes and J.                                                    *)
(* - ABC_TRANSPORT_EXPANSION_PROVED states box expansion; no constant names  *)
(*   the proposition (encoding: the head of                                  *)
(*   ABC/abc_transport_expansion_spec.ml).                                   *)
(*   ABC_TRANSPORT_EXPANSION_RIDE_BATCH_RIGHT, _LETTER, _WORD, _STEP and     *)
(*   _PATH are lemmas.                                                       *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_expansion_schedule.ml";;
needs "ABC/abc_transport_expansion_schedule_proof.ml";;
needs "ABC/abc_transport_expansion_spec.ml";;
needs "ABC/abc_transport_hermite_spec.ml";;
needs "ABC/abc_transport_shuttle.ml";;
needs "ABC/abc_transport_box_main.ml";;
needs "ABC/abc_transport_hermite_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Common Hermite moves at one scale, with node index set J.                 *)
(* ------------------------------------------------------------------------- *)

let abc_transport_expansion_lines = new_definition
 `abc_transport_expansion_lines (s:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (J:K->bool) (node:K->int) (X:real) (h:real) (l:real) <=>
        (!j. j IN J ==> abs(real_of_int(node j)) <= exp(X / &4)) /\
        (!i x t.
           i < s /\ x IN group_carrier(abc_decoder_g s integer_ring) /\
           abs(real_of_int t) <= exp(&2 * X)
           ==> abc_transport_ride (abc_decoder_g s integer_ring) P J
                 (\j. group_mul (abc_decoder_g s integer_ring) x
                        (abc_decoder_simple integer_ring s i (node j)))
                 (\j. group_mul (abc_decoder_g s integer_ring)
                        (group_mul (abc_decoder_g s integer_ring) x
                           (abc_decoder_simple integer_ring s i t))
                        (abc_decoder_simple integer_ring s i (node j)))
                 h l)`;;

(* ------------------------------------------------------------------------- *)
(* Batch over all large masks, remove the small mask by matching, realize    *)
(* as a shuttle for flexible lists.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_EXPANSION_RIDE_BATCH_RIGHT = prove
 (`!(grp:G group) P (s:A->bool) (t:B->bool) x y h l.
        FINITE s /\ FINITE t /\
        (!b. b IN t
             ==> abc_transport_ride grp P s (\a. x(a,b)) (\a. y(a,b)) h l)
        ==> abc_transport_ride grp P (s CROSS t) x y h l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_transport_ride grp P ((s:A->bool) CROSS (t:B->bool))
      ((\p:B#A. (x:A#B->G) (SND p,FST p)) o (\p:A#B. (SND p,FST p)))
      ((\p:B#A. (y:A#B->G) (SND p,FST p)) o (\p:A#B. (SND p,FST p))) h l`
  MP_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_RIDE_REINDEX THEN
    EXISTS_TAC `(t:B->bool) CROSS (s:A->bool)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_RIDE_BATCH] THEN
    REWRITE_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS;
                PAIR_EQ] THEN
    MESON_TAC[];
    REWRITE_TAC[o_DEF; ETA_AX]]);;

let ABC_TRANSPORT_EXPANSION_LETTER = prove
 (`!s P (J:K->bool) node X h l i t x y.
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g s integer_ring)) P /\
        FINITE J /\ abc_transport_expansion_lines s P J node X h l /\
        i < s /\ abs(real_of_int t) <= exp(&2 * X) /\
        (!g. g IN abc_transport_box s X
             ==> x g IN group_carrier(abc_decoder_g s integer_ring)) /\
        (!g. g IN abc_transport_box s X
             ==> y g = group_mul (abc_decoder_g s integer_ring) (x g)
                         (abc_decoder_simple integer_ring s i t)) /\
        (!j. j IN J
             ==> abc_transport_match (abc_transport_box s X) x
                   (\g. group_mul (abc_decoder_g s integer_ring) (x g)
                          (abc_decoder_simple integer_ring s i (node j)))
                   (abc_transport_expansion_strip (&s) X)) /\
        (!j. j IN J
             ==> abc_transport_match (abc_transport_box s X) y
                   (\g. group_mul (abc_decoder_g s integer_ring) (y g)
                          (abc_decoder_simple integer_ring s i (node j)))
                   (abc_transport_expansion_strip (&s) X))
        ==> abc_transport_ride (abc_decoder_g s integer_ring) P
              (abc_transport_box s X CROSS J)
              (\gj. x (FST gj)) (\gj. y (FST gj)) h
              ((abc_transport_expansion_strip (&s) X + l) +
               abc_transport_expansion_strip (&s) X)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_expansion_lines]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(abc_transport_box s X CROSS (J:K->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_BOX_FINITE]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`(&0 + h) + &0`;
    `(abc_transport_expansion_strip (&s) X + l) +
     abc_transport_expansion_strip (&s) X`] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_TRANS THEN
  EXISTS_TAC
   `\gj:(num->num->int)#K.
      group_mul (abc_decoder_g s integer_ring) (y (FST gj))
        (abc_decoder_simple integer_ring s i (node (SND gj)))` THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; GROUP_MUL;
    ABC_TRANSPORT_HERMITE_SIMPLE_IN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_RIDE_TRANS THEN
    EXISTS_TAC
     `\gj:(num->num->int)#K.
        group_mul (abc_decoder_g s integer_ring) (x (FST gj))
          (abc_decoder_simple integer_ring s i (node (SND gj)))` THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; GROUP_MUL;
    ABC_TRANSPORT_HERMITE_SIMPLE_IN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_TRANSPORT_EXPANSION_RIDE_BATCH_RIGHT THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE] THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC ABC_TRANSPORT_RIDE_OF_MATCH THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE];
      MATCH_MP_TAC ABC_TRANSPORT_RIDE_BATCH THEN
      ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE] THEN
      X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC ABC_TRANSPORT_EXPANSION_RIDE_BATCH_RIGHT THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_RIDE_SYMM; ABC_TRANSPORT_RIDE_OF_MATCH;
      ABC_TRANSPORT_BOX_FINITE]]);;

let ABC_TRANSPORT_EXPANSION_WORD = prove
 (`!s P (J:K->bool) node X Y h l u.
        FINITE J /\
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g s integer_ring)) P /\
        1000 <= s /\ &s pow 4 <= X /\ Y = (&1 + &1 / (&8 * &s)) * X /\
        abc_transport_expansion_lines s P J node X h l /\
        u IN abc_transport_box s Y
        ==> abc_transport_ride (abc_decoder_g s integer_ring) P
              (abc_transport_box s X CROSS J) (\gj. FST gj)
              (\gj. group_mul (abc_decoder_g s integer_ring) (FST gj) u)
              (&(abc_transport_word_length s) * h)
              (&(abc_transport_word_length s) *
               ((abc_transport_expansion_strip (&s) X + l) +
                abc_transport_expansion_strip (&s) X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC ABC_TRANSPORT_BOX_EXISTS_WORD_FIELD THEN
  DISCH_THEN(MP_TAC o SPECL [`s:num`; `X:real`; `Y:real`;
                             `u:num->num->int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ww:num->num->num->int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE(abc_transport_box s X CROSS (J:K->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_BOX_FINITE]; ALL_TAC] THEN
  SPEC_TAC(`abc_transport_word_length s`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[REAL_MUL_LZERO] THEN
    SUBGOAL_THEN
     `abc_transport_ride (abc_decoder_g s integer_ring) P
        (abc_transport_box s X CROSS (J:K->bool))
        (\gj. FST gj) (\gj. FST gj) (&0) (&0)`
    MP_TAC THENL [ASM_SIMP_TAC[ABC_TRANSPORT_RIDE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_RIDE_EQ;
      IN_CROSS; GROUP_MUL_RID; ABC_ASSEMBLY_ASSEMBLE_BOX_IN];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `t:int`
    STRIP_ASSUME_TAC) o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `!k j. j IN J
          ==> abc_transport_match (abc_transport_box s X)
                (\g. group_mul (abc_decoder_g s integer_ring) g
                       ((ww:num->num->num->int) k))
                (\g. group_mul (abc_decoder_g s integer_ring)
                       (group_mul (abc_decoder_g s integer_ring) g (ww k))
                       (abc_decoder_simple integer_ring s i
                          ((node:K->int) j)))
                (abc_transport_expansion_strip (&s) X)`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_transport_expansion_strip] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abc_transport_expansion_lines]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_TRANS THEN
  EXISTS_TAC
   `\gj:(num->num->int)#K.
      group_mul (abc_decoder_g s integer_ring) (FST gj)
        ((ww:num->num->num->int) n)` THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; GROUP_MUL;
    ABC_ASSEMBLY_ASSEMBLE_BOX_IN] THEN
  MP_TAC(ISPECL
   [`\g. group_mul (abc_decoder_g s integer_ring) g
           ((ww:num->num->num->int) n)`;
    `\g. group_mul (abc_decoder_g s integer_ring) g
           ((ww:num->num->num->int) (n + 1))`]
   (GENL [`x:(num->num->int)->num->num->int`;
          `y:(num->num->int)->num->num->int`]
     (SPEC_ALL ABC_TRANSPORT_EXPANSION_LETTER))) THEN
  REWRITE_TAC[ADD1] THEN ASM_SMT_TAC[GROUP_MUL; GROUP_MUL_ASSOC;
    ABC_DECODER_SIMPLE_IN; INTEGER_RING; ABC_ASSEMBLY_ASSEMBLE_BOX_IN]);;

let ABC_TRANSPORT_EXPANSION_WORD_SHUTTLE = prove
 (`!s P (J:K->bool) node X Y h l.
        FINITE J /\ ~(J = {}) /\
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g s integer_ring)) P /\
        1000 <= s /\ &s pow 4 <= X /\ Y = (&1 + &1 / (&8 * &s)) * X /\
        abc_transport_expansion_lines s P J node X h l
        ==> abc_transport_shuttle (abc_decoder_g s integer_ring) P
              (abc_transport_box s X) (\g. g) (abc_transport_box s Y) (\u. u)
              (&(abc_transport_word_length s) * h)
              (&(abc_transport_word_length s) *
               ((abc_transport_expansion_strip (&s) X + l) +
                abc_transport_expansion_strip (&s) X) +
               abc_transport_expansion_strip (&s) X)
              (CARD(abc_transport_box s Y CROSS
                    (abc_transport_box s X CROSS J)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `Y = (&1 + &1 / (&8 * &s)) * X` (ASSUME_TAC o SYM) THEN
  ASSUME_TAC(SPEC `s:num` ABC_ASSEMBLY_ASSEMBLE_BOX_IN) THEN
  SUBGOAL_THEN
   `FINITE(abc_transport_box s X CROSS (J:K->bool)) /\
    FINITE(abc_transport_box s Y CROSS
           (abc_transport_box s X CROSS (J:K->bool)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; ABC_TRANSPORT_BOX_FINITE]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_OF_RIDE THEN
  MAP_EVERY EXISTS_TAC [`FST o (SND:(num->num->int)#(num->num->int)#K->
                                     (num->num->int)#K)`;
                        `FST:(num->num->int)#(num->num->int)#K->
                             (num->num->int)`] THEN
  ASM_REWRITE_TAC[ABC_TRANSPORT_BOX_FINITE] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[CROSS_EQ_EMPTY; DE_MORGAN_THM] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[ABC_TRANSPORT_BOX_ID];
    ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_COMP; ABC_TRANSPORT_BOX_FINITE;
      ABC_TRANSPORT_EVEN_FIBERS_FST; ABC_TRANSPORT_EVEN_FIBERS_SND];
    ASM_SIMP_TAC[ABC_TRANSPORT_EVEN_FIBERS_FST];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`&(abc_transport_word_length s) * h + &0`;
    `&(abc_transport_word_length s) *
     ((abc_transport_expansion_strip (&s) X + l) +
      abc_transport_expansion_strip (&s) X) +
     abc_transport_expansion_strip (&s) X`] THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_TRANS THEN
  EXISTS_TAC
   `\p:(num->num->int)#(num->num->int)#K.
      group_mul (abc_decoder_g s integer_ring) (FST(SND p)) (FST p)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_MESON_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_RIDE_BATCH THEN
    ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE] THEN
    X_GEN_TAC `u:num->num->int` THEN DISCH_TAC THEN
    ASM_MESON_TAC[ABC_TRANSPORT_EXPANSION_WORD];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_EXPANSION_RIDE_BATCH_RIGHT THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_BOX_FINITE; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_RIDE_OF_MATCH; ABC_TRANSPORT_BOX_FINITE;
    abc_transport_expansion_strip; ABC_TRANSPORT_BOX_MATCH_MUL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Conclusion from box geometry and Hermite interpolation.                   *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG = prove
 (`!s P a q.
        abc_decoder_packet_sys_strong s P a q
        ==> abc_decoder_packet_sys
              (group_carrier(abc_decoder_g s integer_ring)) P`,
  MATCH_ACCEPT_TAC ABC_DECODER_PACKET_SYS_STRONG_IMP_SYS);;

let ABC_TRANSPORT_EXPANSION_HERMITE_LINES = prove
 (`!s P a sg X m nu.
        (!i g t.
           i < s /\ g IN group_carrier(abc_decoder_g s integer_ring)
           ==> abc_transport_ride (abc_decoder_g s integer_ring) P
                 ({u | u < m} CROSS {v | v < nu})
                 (\j. group_mul (abc_decoder_g s integer_ring) g
                        (abc_decoder_simple integer_ring s i (&(FST j))))
                 (\j. group_mul (abc_decoder_g s integer_ring) g
                        (abc_decoder_simple integer_ring s i
                           (t + &(FST j))))
                 (((&10 * &m) * &nu) * log((&2 + &m) + abs(real_of_int t)))
                 (((&10 * &s pow 3) * sg) / a)) /\
        &m <= exp(X / &4)
        ==> abc_transport_expansion_lines s P
              ({u | u < m} CROSS {v | v < nu}) (\j. &(FST j)) X
              (abc_transport_expansion_charge X (&m) (&nu))
              (((&10 * &s pow 3) * sg) / a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_transport_expansion_lines] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CROSS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:num->num->int`; `t:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`((&10 * &m) * &nu) * log((&2 + &m) + abs(real_of_int t))`;
    `((&10 * &s pow 3) * sg) / a`] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (MATCH_MP
      (TAUT `(a ==> (b <=> c)) ==> b ==> a ==> c`)
      (SPEC_ALL ABC_TRANSPORT_SHUTTLE_RIDE_EQ))) THEN
    ASM_SMT_TAC[ABC_DECODER_SIMPLE_ADD; INTEGER_RING; GROUP_MUL_ASSOC;
      ABC_DECODER_SIMPLE_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_transport_expansion_charge; REAL_LE_LMUL; REAL_LE_MUL;
    LIB_RLOG_POS; LOG_MONO_LE_IMP]);;

let ABC_TRANSPORT_EXPANSION_STEP = prove
 (`!s a X Y sg h l.
        1000 <= s /\ &0 < a /\ a <= &1 / &4 /\
        Y = (&1 + &1 / (&8 * &s)) * X /\
        abc_transport_expansion_funded (&s) a X sg h l
        ==> ?N. !q. N <= q
                ==> !P. abc_decoder_packet_sys_strong s P a q
                        ==> ?D. D <= q EXP 2 /\
                                abc_transport_shuttle
                                  (abc_decoder_g s integer_ring) P
                                  (abc_transport_box s X) (\g. g)
                                  (abc_transport_box s Y) (\g. g)
                                  (&q * h) l D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN `Y = (&1 + &1 / (&8 * &s)) * X` (ASSUME_TAC o SYM) THEN
  UNDISCH_TAC `abc_transport_expansion_funded (&s) a X sg h l` THEN
  REWRITE_TAC[abc_transport_expansion_funded] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_HERMITE_ESTABLISHED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "N1")) THEN
  MP_TAC(SPEC `&(CARD(abc_transport_box s Y)) *
               (&(CARD(abc_transport_box s X)) * exp(X / &4))`
         REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  X_GEN_TAC `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                     ((num->num->int)->idx->idx->int)` THEN
  DISCH_TAC THEN
  REMOVE_THEN "N1" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(X_CHOOSE_THEN `m:num`
    (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) o MATCH_MP th)) THEN
  SUBGOAL_THEN `&m <= exp(X / &4)` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `&nu <= &q` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sg * &q` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_decoder_packet_sys (group_carrier(abc_decoder_g s integer_ring)) P`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:num`; `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
               ((num->num->int)->idx->idx->int)`;
    `{u:num | u < m} CROSS {v:num | v < nu}`; `\j:num#num. &(FST j):int`;
    `X:real`; `Y:real`; `abc_transport_expansion_charge X (&m) (&nu)`;
    `((&10 * &s pow 3) * sg) / a`] ABC_TRANSPORT_EXPANSION_WORD_SHUTTLE) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CROSS_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABC_TRANSPORT_EXPANSION_HERMITE_LINES THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  EXISTS_TAC `CARD(abc_transport_box s Y CROSS
                   (abc_transport_box s X CROSS
                    ({u:num | u < m} CROSS {v:num | v < nu})))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_NUMSEG_LT;
      ABC_TRANSPORT_BOX_FINITE; CARD_NUMSEG_LT; GSYM REAL_OF_NUM_LE;
      GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `(&(CARD(abc_transport_box s Y)) *
      (&(CARD(abc_transport_box s X)) * exp(X / &4))) * &q` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL2];
      ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_MONO; ABC_TRANSPORT_BOX_LENGTH_BOUND;
    abc_transport_expansion_fee]);;

let ABC_TRANSPORT_EXPANSION_PATH = prove
 (`!s a L sg h l j.
        1000 <= s /\ &0 < a /\ a <= &1 / &4 /\
        (!i. i < j
             ==> abc_transport_expansion_funded (&s) a
                   (abc_transport_expansion_level (&s) L i) (sg i) (h i)
                   (l i))
        ==> ?N. !q. N <= q
                ==> !P. abc_decoder_packet_sys_strong s P a q
                        ==> ?D. D <= q EXP (1 + 2 * j) /\
                                abc_transport_shuttle
                                  (abc_decoder_g s integer_ring) P
                                  (abc_transport_box s L) (\g. g)
                                  (abc_transport_box s
                                     (abc_transport_expansion_level (&s) L j))
                                  (\g. g)
                                  (&q * sum {i | i < j} h)
                                  (sum {i | i < j} l) D`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    REWRITE_TAC[abc_transport_expansion_level; real_pow; REAL_MUL_LID;
                LT; EMPTY_GSPEC; SUM_CLAUSES; REAL_MUL_RZERO;
                MULT_CLAUSES; ADD_CLAUSES; EXP_1] THEN
    EXISTS_TAC `CARD(abc_transport_box s L)` THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `CARD(abc_transport_box s L)` THEN
    ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_REFL; ABC_TRANSPORT_BOX_FINITE;
      ABC_TRANSPORT_BOX_ID;
      ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `i < j ==> i < SUC j`] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "N1")) THEN
  MP_TAC(SPECL [`s:num`; `a:real`;
                `abc_transport_expansion_level (&s) L j`;
                `abc_transport_expansion_level (&s) L (SUC j)`;
                `(sg:num->real) j`; `(h:num->real) j`; `(l:num->real) j`]
         ABC_TRANSPORT_EXPANSION_STEP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `j < SUC j`; ADD1;
                 ABC_TRANSPORT_EXPANSION_LEVEL_SUCC];
    DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "N2"))] THEN
  EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  X_GEN_TAC `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                     ((num->num->int)->idx->idx->int)` THEN
  DISCH_TAC THEN
  REMOVE_THEN "N2" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(X_CHOOSE_THEN `D2:num` STRIP_ASSUME_TAC o
    MATCH_MP th)) THEN
  REMOVE_THEN "N1" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(X_CHOOSE_THEN `D1:num` STRIP_ASSUME_TAC o
    MATCH_MP th)) THEN
  EXISTS_TAC `D1 * D2:num` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `q EXP (1 + 2 * SUC j) = q EXP (1 + 2 * j) * q EXP 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_EXPANSION_SUM_LT_SUC; REAL_ADD_LDISTRIB;
    ABC_TRANSPORT_SHUTTLE_TRANS; ABC_TRANSPORT_BOX_FINITE;
    ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG; ABC_TRANSPORT_BOX_SUBSET]);;

let ABC_TRANSPORT_EXPANSION_PROVED = prove
 (`!s a R L.
      10 EXP 6 <= s /\ &0 < a /\ a <= &1 / &4 /\ &s <= R /\ &1 / a <= R /\
      R pow 8 <= L
      ==> !j L'.
            L' = (&1 + &1 / (&8 * &s)) pow j * L
            ==> ?e N. !q. N <= q
                      ==> !P. abc_decoder_packet_sys_strong s P a q
                              ==> ?D. D <= q EXP e /\
                                      abc_transport_shuttle
                                        (abc_decoder_g s integer_ring) P
                                        (abc_transport_box s L) (\g. g)
                                        (abc_transport_box s L') (\g. g)
                                        ((&q * L') * exp L)
                                        (exp(--L / (&64 * &s))) D`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `L' = abc_transport_expansion_level (&s) L j` SUBST1_TAC
  THENL [ASM_REWRITE_TAC[abc_transport_expansion_level]; ALL_TAC] THEN
  MP_TAC(SPECL [`&s:real`; `a:real`; `R:real`; `L:real`; `j:num`]
    ABC_TRANSPORT_EXPANSION_SCHEDULED) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE;
    abc_transport_expansion_scheduled; abc_transport_expansion_path_budgets]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:num->real` (X_CHOOSE_THEN `h:num->real`
    (X_CHOOSE_THEN `l:num->real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_EXPANSION_PATH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "N")) THEN
  MAP_EVERY EXISTS_TAC [`1 + 2 * j`; `N:num`] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_MONO; REAL_MUL_ASSOC; REAL_LE_LMUL]);;
