(* ========================================================================= *)
(* Constructing transport networks (paper, section 8). Box expansion gives   *)
(* shuttles between the starting and hub boxes and between the hub and the   *)
(* far boxes, with one common length parameter, polynomial in q for the      *)
(* fixed plan (ABC_ASSEMBLY_NETWORK_PROOF_SIMULTANEOUS). Each leg out of the *)
(* hub composes three shuttles: expand to the far box, match it with its     *)
(* central translate, return in the translated frame to the hub scale        *)
(* (ABC_ASSEMBLY_NETWORK_PROOF_LEG_SHUTTLE). Riding all shuttles on common   *)
(* lists gives the network (ABC_ASSEMBLY_NETWORK_PROOF_REALIZE,              *)
(* ABC_ASSEMBLY_NETWORKS_EXIST).                                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - abc_assembly_network_proof_between s P q L L' D (the output of box      *)
(*   expansion from scale L to scale L') is the shuttle of                   *)
(*   ABC/abc_transport_defs.ml between the boxes abc_transport_box s L and   *)
(*   abc_transport_box s L' (identity lists) with height (q L') exp L and    *)
(*   leakage exp(-L/(64 s)), s the Witt length of the seed.                  *)
(* - In ABC_ASSEMBLY_NETWORK_PROOF_SIMULTANEOUS the index set is a FINITE    *)
(*   set ix of any type. Box expansion is not a hypothesis: the proof cites  *)
(*   the theorem ABC_TRANSPORT_EXPANSION_PROVED of                           *)
(*   ABC/abc_transport_expansion_path.ml, so this file also needs that file. *)
(*   The match of a box with its central translate is not a hypothesis       *)
(*   either: the proof of ABC_ASSEMBLY_NETWORK_PROOF_LEG_SHUTTLE cites the   *)
(*   theorem ABC_TRANSPORT_BOX_MATCH_CENTRAL_FIELD of                        *)
(*   ABC/abc_transport_box_main.ml, so this file also needs that file.       *)
(* - The typing of the packet system P in                                    *)
(*   ABC_ASSEMBLY_NETWORK_PROOF_LEG_SHUTTLE and _REALIZE is the hypothesis   *)
(*   abc_decoder_packet_sys for the group abc_decoder_g s integer_ring; in   *)
(*   ABC_ASSEMBLY_NETWORKS_EXIST it follows from                             *)
(*   abc_decoder_packet_sys_strong.                                          *)
(* - ABC_ASSEMBLY_NETWORKS_EXIST states that two-stage networks of           *)
(*   polynomial size exist; no constant names this proposition (encoding:    *)
(*   the head of ABC/abc_assembly_network.ml).                               *)
(* - Lemma ABC_ASSEMBLY_NETWORK_PROOF_SHUTTLE_EQ: a shuttle only depends on  *)
(*   its lists on the index sets (from the ride congruence                   *)
(*   ABC_TRANSPORT_SHUTTLE_RIDE_EQ of ABC/abc_transport_shuttle.ml).         *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_network.ml";;
needs "ABC/abc_transport_shuttle.ml";;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_box_main.ml";;
needs "ABC/abc_transport_expansion_path.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Output guarantee of expansion from L to L'.                               *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_network_proof_between = new_definition
 `abc_assembly_network_proof_between (s:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (q:num) (L:real) (L':real) (D:num) <=>
    abc_transport_shuttle (abc_decoder_g s integer_ring) P
      (abc_transport_box s L) (\g. g) (abc_transport_box s L') (\g. g)
      ((&q * L') * exp L) (exp(--L / (&64 * &s))) D`;;

(* ------------------------------------------------------------------------- *)
(* Simultaneous expansion for a fixed finite set of endpoints.               *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_NETWORK_PROOF_SIMULTANEOUS = prove
 (`!(sc:real#num) (seed:abc_seed) (ix:J->bool) (L:J->real) (L':J->real).
        abc_scale sc /\ abc_seed sc seed /\
        FINITE ix /\
        (!i. i IN ix ==> (abc_scale_s sc pow 7) pow 8 <= L i) /\
        (!i. i IN ix
             ==> ?t:num. L' i =
                         (&1 + &1 / (&8 * &(abc_seed_s seed))) pow t * L i)
        ==> ?e N. !q. N <= q
              ==> !P. abc_decoder_packet_sys_strong (abc_seed_s seed) P
                        (abc_scale_a sc) q
                      ==> ?D. D <= q EXP e /\
                              !i. i IN ix
                                  ==> abc_assembly_network_proof_between
                                        (abc_seed_s seed) P q (L i) (L' i) D`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "t") THEN
  SUBGOAL_THEN
   `!i. ?e N. i IN ix
          ==> !q. N <= q
              ==> !P. abc_decoder_packet_sys_strong (abc_seed_s seed) P
                        (abc_scale_a sc) q
                      ==> ?D. D <= q EXP e /\
                              abc_assembly_network_proof_between
                                (abc_seed_s seed) P q ((L:J->real) i)
                                ((L':J->real) i) D`
  (X_CHOOSE_THEN `ee:J->num` (X_CHOOSE_THEN `NN:J->num` (LABEL_TAC "each")) o
   REWRITE_RULE[SKOLEM_THM]) THENL
   [X_GEN_TAC `i:J` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "t" (X_CHOOSE_TAC `t:num` o C MATCH_MP (ASSUME `(i:J) IN ix`)) THEN
    MP_TAC(SPECL [`abc_seed_s seed`; `abc_scale_a sc`;
                  `abc_scale_s sc pow 7`; `(L:J->real) i`]
      ABC_TRANSPORT_EXPANSION_PROVED) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_ASSEMBLY_ESTIMATES_SEED) THEN
      ASM_SIMP_TAC[ABC_SCALE_A_POS; ABC_SCALE_A_LE; ABC_SCALE_INV_A;
                   REAL_LE_REFL] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `abc_seed sc seed` THEN SIMP_TAC[abc_seed]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `abc_scale_s sc` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      ASM_SMT_TAC[REAL_POW_MONO; ABC_SCALE_S_GT_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[abc_assembly_network_proof_between];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ee:J->num`; `ix:J->bool`] UPPER_BOUND_FINITE_SET) THEN
  MP_TAC(ISPECL [`NN:J->num`; `ix:J->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN DISCH_THEN(X_CHOOSE_TAC `emax:num`) THEN
  MAP_EVERY EXISTS_TAC [`emax * CARD(ix:J->bool)`; `MAX 1 M`] THEN
  X_GEN_TAC `q:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX 1 M <= q <=> 1 <= q /\ M <= q`] THEN
  STRIP_TAC THEN X_GEN_TAC
   `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
          ((num->num->int)->idx->idx->int)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?Dd. !i. i IN ix
             ==> Dd i <= q EXP (ee:J->num) i /\
                 abc_assembly_network_proof_between (abc_seed_s seed) P q
                   ((L:J->real) i) ((L':J->real) i) (Dd i)`
  (X_CHOOSE_THEN `Dd:J->num` (LABEL_TAC "D")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[LE_TRANS];
    ALL_TAC] THEN
  EXISTS_TAC `nproduct (ix:J->bool) (Dd:J->num)` THEN
  SUBGOAL_THEN `!i:J. i IN ix ==> 0 < (Dd:J->num) i` ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_assembly_network_proof_between; abc_transport_shuttle];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LE_TRANS; NPRODUCT_LE; LE_EXP; NPRODUCT_CONST; EXP_EXP];
    ALL_TAC] THEN
  X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REMOVE_THEN "D" (MP_TAC o SPEC `i:J`) THEN
  ASM_REWRITE_TAC[abc_assembly_network_proof_between] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_ENLARGE THEN
  EXISTS_TAC `(Dd:J->num) i` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM NPRODUCT_DELETE] THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The shuttle for a leg out of the hub.                                     *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_NETWORK_PROOF_SHUTTLE_EQ = prove
 (`!(grp:G group) P (s:I->bool) (x:I->G) x' (t:K->bool) (y:K->G) y' h l D.
        (!i. i IN s ==> x i = x' i) /\ (!i. i IN t ==> y i = y' i) /\
        abc_transport_shuttle grp P s x t y h l D
        ==> abc_transport_shuttle grp P s x' t y' h l D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_shuttle] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num->bool`; `f:num->I`; `g:num->K`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_RIDE_EQ; abc_transport_even_fibers; o_THM]);;

let ABC_ASSEMBLY_NETWORK_PROOF_LEG_SHUTTLE = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (q:num) (D:num) (i:num) (j:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g (abc_seed_s seed) integer_ring)) P /\
        i < abc_scale_big_n sc /\ j < abc_scale_n sc /\
        abc_assembly_network_proof_between (abc_seed_s seed) P q
          (abc_assembly_plan_hub r) (abc_assembly_plan_far r i) D
        ==> abc_transport_shuttle
              (abc_decoder_g (abc_seed_s seed) integer_ring) P
              (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r))
              (\g. g)
              (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r))
              (\g. group_mul (abc_decoder_g (abc_seed_s seed) integer_ring) g
                     (abc_decoder_central integer_ring (abc_seed_s seed)
                        (abc_assembly_plan_y seed r i j)))
              (((&q * abc_assembly_plan_far r i) *
                exp(abc_assembly_plan_hub r) + &0) +
               (&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r))
              (exp(--abc_scale_kappa sc * abc_scale_b sc)) D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_assembly_network_proof_between] THEN
  STRIP_TAC THEN
  ABBREV_TAC `s = abc_seed_s seed` THEN
  ABBREV_TAC `yy = abc_assembly_plan_y seed r i j` THEN
  ABBREV_TAC `G = abc_decoder_g s integer_ring` THEN
  SUBGOAL_THEN `1000 <= s /\ ~(s = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_seed];
    ALL_TAC] THEN
  SUBGOAL_THEN `abc_decoder_central integer_ring s yy IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_CENTRAL_IN; INTEGER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!L. abc_transport_box s L SUBSET group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ABC_TRANSPORT_BOX_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&s pow 4 <= abc_assembly_plan_far r i /\
    abs(real_of_int yy) <= exp(abc_assembly_plan_far r i / &2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_ASSEMBLY_PLAN_THRESHOLD_PRIME;
     ABC_ASSEMBLY_PLAN_START_LE_HUB; ABC_ASSEMBLY_PLAN_HUB_LE_FAR;
     ABC_ASSEMBLY_PLAN_Y_SMALL];
    ALL_TAC] THEN
  (* the match at the far scale *)
  SUBGOAL_THEN
   `abc_transport_shuttle G P
      (abc_transport_box s (abc_assembly_plan_far r i)) (\g. g)
      (abc_transport_box s (abc_assembly_plan_far r i))
      (\g. group_mul G (abc_decoder_central integer_ring s yy) g)
      (&0) (exp(--abc_assembly_plan_far r i / (&16 * &s))) D`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_ENLARGE THEN
    EXISTS_TAC `CARD(abc_transport_box s (abc_assembly_plan_far r i))` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [abc_transport_shuttle]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_OF_MATCH THEN
    REWRITE_TAC[ABC_TRANSPORT_BOX_FINITE; GSYM MEMBER_NOT_EMPTY] THEN
    CONJ_TAC THENL [MESON_TAC[ABC_TRANSPORT_BOX_ID]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
    MATCH_MP_TAC ABC_TRANSPORT_BOX_MATCH_CENTRAL_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `cc = (&q * abc_assembly_plan_far r i) *
                   exp(abc_assembly_plan_hub r)` THEN
  ABBREV_TAC `l1 = exp(--abc_assembly_plan_hub r / (&64 * &s))` THEN
  ABBREV_TAC `l2 = exp(--abc_assembly_plan_far r i / (&16 * &s))` THEN
  SUBGOAL_THEN
   `abc_transport_shuttle G P
      (abc_transport_box s (abc_assembly_plan_far r i))
      (\g. group_mul G (abc_decoder_central integer_ring s yy) g)
      (abc_transport_box s (abc_assembly_plan_hub r))
      (\g. group_mul G (abc_decoder_central integer_ring s yy) g) cc l1 D`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_LEFT_TRANSLATE THEN
    ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_SYMM];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_ASSEMBLY_NETWORK_PROOF_SHUTTLE_EQ THEN
  EXISTS_TAC `\g:num->num->int. g` THEN
  EXISTS_TAC `\g. group_mul G (abc_decoder_central integer_ring s yy) g` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_CENTRAL_COMM; INTEGER_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_MONO THEN
  MAP_EVERY EXISTS_TAC [`(cc + &0) + cc`; `(l1 + l2) + l1`] THEN
  ASM_SMT_TAC[ABC_ASSEMBLY_PLAN_LEAK_AFTER;
    ABC_TRANSPORT_SHUTTLE_TRANS_SAME; ABC_TRANSPORT_BOX_FINITE; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Realize the two stages on common lists.                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_NETWORK_PROOF_REALIZE = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (q:num) (D:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g (abc_seed_s seed) integer_ring)) P /\
        abc_assembly_network_proof_between (abc_seed_s seed) P q
          (abc_assembly_plan_start r) (abc_assembly_plan_hub r) D /\
        (!i. i < abc_scale_big_n sc
             ==> abc_assembly_network_proof_between (abc_seed_s seed) P q
                   (abc_assembly_plan_hub r) (abc_assembly_plan_far r i) D)
        ==> ?net. abc_assembly_network sc seed r q P net /\
                  CARD (abc_assembly_network_d net) = D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_transport_shuttle (abc_decoder_g (abc_seed_s seed) integer_ring) P
      (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_start r))
      (\g. g)
      (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r))
      (\g. g)
      ((&q * abc_assembly_plan_hub r) * exp(abc_assembly_plan_start r))
      (exp(--abc_scale_lam sc * abc_scale_b sc)) D`
  MP_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_MONO; abc_assembly_network_proof_between;
      ABC_ASSEMBLY_PLAN_LEAK_START];
    ALL_TAC] THEN
  REWRITE_TAC[abc_transport_shuttle] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "first")))) THEN
  MP_TAC(ISPECL
   [`{k:num | k < D}`;
    `abc_transport_box (abc_seed_s seed) (abc_assembly_plan_start r)`]
    ABC_TRANSPORT_EVEN_FIBERS_EXISTS_OF_DVD) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; ABC_TRANSPORT_BOX_FINITE] THEN
  DISCH_THEN(X_CHOOSE_TAC `minus:num->num->num->int`) THEN
  MP_TAC(ISPECL
   [`{k:num | k < D}`;
    `abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r)`]
    ABC_TRANSPORT_EVEN_FIBERS_EXISTS_OF_DVD) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; ABC_TRANSPORT_BOX_FINITE] THEN
  DISCH_THEN(X_CHOOSE_TAC `plus:num->num->num->int`) THEN
  REMOVE_THEN "first" (MP_TAC o SPECL
   [`{k:num | k < D}`; `minus:num->num->num->int`;
    `plus:num->num->num->int`]) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; DIVIDES_REFL;
    abc_transport_ride; abc_transport_trip; o_DEF; ETA_AX] THEN
  DISCH_THEN(X_CHOOSE_TAC `via:num->num->int` o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!i j. ?R. i < abc_scale_big_n sc /\ j < abc_scale_n sc
              ==> abc_transport_good
                    (abc_decoder_g (abc_seed_s seed) integer_ring) P
                    {k:num | k < D} plus
                    (\x. group_mul
                           (abc_decoder_g (abc_seed_s seed) integer_ring)
                           (plus x)
                           (abc_decoder_central integer_ring (abc_seed_s seed)
                              (abc_assembly_plan_y seed r i j)))
                    R
                    (((&q * abc_assembly_plan_far r i) *
                      exp(abc_assembly_plan_hub r) + &0) +
                     (&q * abc_assembly_plan_far r i) *
                     exp(abc_assembly_plan_hub r))
                    (exp(--abc_scale_kappa sc * abc_scale_b sc))`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC `i < abc_scale_big_n sc /\ j < abc_scale_n sc` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL ABC_ASSEMBLY_NETWORK_PROOF_LEG_SHUTTLE) THEN
    ASM_SIMP_TAC[abc_transport_shuttle; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
      DIVIDES_REFL; abc_transport_ride; abc_transport_trip; o_DEF; ETA_AX];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `leg:num->num->num->num->int`)] THEN
  EXISTS_TAC `abc_assembly_network_mk {k:num | k < D} minus plus via leg` THEN
  ASM_SIMP_TAC[abc_assembly_network; abc_assembly_network_d;
    abc_assembly_network_minus; abc_assembly_network_plus;
    abc_assembly_network_via; abc_assembly_network_leg; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two-stage networks of polynomial size.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_NETWORKS_EXIST = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan).
      abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r
      ==> ?e:num. ?N:num. !q:num. N <= q
            ==> !P. abc_decoder_packet_sys_strong (abc_seed_s seed) P
                      (abc_scale_a sc) q
                    ==> ?net. abc_assembly_network sc seed r q P net /\
                              CARD (abc_assembly_network_d net) <= q EXP e`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sc:real#num`; `seed:abc_seed`; `{i:num | i <= abc_scale_big_n sc}`;
    `\i:num. if i = abc_scale_big_n sc then abc_assembly_plan_start r
             else abc_assembly_plan_hub r`;
    `\i:num. if i = abc_scale_big_n sc then abc_assembly_plan_hub r
             else abc_assembly_plan_far r i`]
    ABC_ASSEMBLY_NETWORK_PROOF_SIMULTANEOUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
   ASM_SMT_TAC[ABC_ASSEMBLY_PLAN_THRESHOLD; ABC_ASSEMBLY_PLAN_START_LE_HUB;
     abc_assembly_plan];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num`
    (X_CHOOSE_THEN `N:num` (LABEL_TAC "sim"))) THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `N:num`] THEN
  ASM_SMT_TAC[ABC_ASSEMBLY_NETWORK_PROOF_REALIZE;
    ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG]);;
