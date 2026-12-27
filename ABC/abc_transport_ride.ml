(* ========================================================================= *)
(* Transport between concrete lists (Section 7.1): composition, matching,    *)
(* reindexing, batching and left translation of trips and rides. The         *)
(* length-flexible API is in ABC/abc_transport_shuttle.ml.                   *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_defs.ml and ABC/abc_transport_good.ml):   *)
(* a reindexing is a bijection BIJ e t s, and the reindexed list is x o e;   *)
(* lists indexed by a product are indexed by s CROSS t. Typing hypotheses    *)
(* as in ABC/abc_transport_good.ml.                                          *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_good.ml";;
needs "ABC/abc_transport_match.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Trips.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_TRIP_MONO = prove
 (`!(grp:G group) P (s:I->bool) x y h h' l l'.
        abc_transport_trip grp P s x y h l /\ h <= h' /\ l <= l'
        ==> abc_transport_trip grp P s x y h' l'`,
  REWRITE_TAC[abc_transport_trip] THEN MESON_TAC[ABC_TRANSPORT_GOOD_MONO]);;

let ABC_TRANSPORT_TRIP_TRANS = prove
 (`!(grp:G group) P (s:I->bool) x y z h h' l l'.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp /\
                 z i IN group_carrier grp) /\
        abc_transport_trip grp P s x y h l /\
        abc_transport_trip grp P s y z h' l'
        ==> abc_transport_trip grp P s x z (h + h') (l + l')`,
  REWRITE_TAC[abc_transport_trip] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `rmatrix_mul integer_ring (s:I->bool) s s R' R` THEN
  ASM_SMT_TAC[ABC_TRANSPORT_GOOD_TRANS]);;

let ABC_TRANSPORT_TRIP_REINDEX = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l e f.
        FINITE s /\ BIJ e t s /\ BIJ f t s /\
        abc_transport_trip grp P s x y h l
        ==> abc_transport_trip grp P t (x o e) (y o f) h l`,
  REWRITE_TAC[abc_transport_trip] THEN MESON_TAC[ABC_TRANSPORT_GOOD_REINDEX]);;

let ABC_TRANSPORT_TRIP_OF_MATCH = prove
 (`!(grp:G group) P (s:I->bool) x y l.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        abc_transport_match s x y l
        ==> abc_transport_trip grp P s x y (&0) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_match] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:I->I` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `abc_transport_trip grp P (s:I->bool) (x:I->G)
                 ((y:I->G) o (e:I->I)) (&0) l`
  MP_TAC THENL
   [REWRITE_TAC[abc_transport_trip] THEN
    EXISTS_TAC `rmatrix_1 integer_ring (s:I->bool)` THEN
    MATCH_MP_TAC ABC_TRANSPORT_GOOD_ONE THEN ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`grp:G group`;
                 `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                         (G->idx->idx->int)`;
                 `s:I->bool`; `s:I->bool`; `x:I->G`; `(y:I->G) o (e:I->I)`;
                 `&0`; `l:real`; `\i:I. i`; `inverse(e:I->I)`]
         ABC_TRANSPORT_TRIP_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ; PERMUTES_INVERSE; PERMUTES_IN_IMAGE;
     PERMUTES_INJECTIVE; PERMUTES_SURJECTIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:I->G) o (\i:I. i) = x /\
                ((y:I->G) o (e:I->I)) o inverse e = y`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; PERMUTES_INVERSES]);;

let ABC_TRANSPORT_TRIP_BATCH = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l.
        FINITE s /\ FINITE t /\
        (!i. i IN s
             ==> abc_transport_trip grp P t (\k. x(i,k)) (\k. y(i,k)) h l)
        ==> abc_transport_trip grp P (s CROSS t) x y h l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_trip] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `A:I->K->K->int` o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  MP_TAC(ISPECL [`grp:G group`;
                 `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                         (G->idx->idx->int)`;
                 `t:K->bool`; `s:I->bool`; `A:I->K->K->int`;
                 `\w:K#I. (x:I#K->G) (SND w,FST w)`;
                 `\w:K#I. (y:I#K->G) (SND w,FST w)`; `h:real`; `l:real`]
         ABC_TRANSPORT_GOOD_BLOCK_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`grp:G group`;
                 `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                         (G->idx->idx->int)`;
                 `(t:K->bool) CROSS (s:I->bool)`;
                 `(s:I->bool) CROSS (t:K->bool)`;
                 `\w:K#I. (x:I#K->G) (SND w,FST w)`;
                 `\w:K#I. (y:I#K->G) (SND w,FST w)`;
                 `tr_matrix_approx_factor_block_diagonal integer_ring s t t
                    (A:I->K->K->int)`;
                 `h:real`; `l:real`;
                 `\w:I#K. (SND w,FST w)`; `\w:I#K. (SND w,FST w)`]
         ABC_TRANSPORT_GOOD_REINDEX) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN ANTS_TAC THENL
   [REWRITE_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS;
                PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Rides.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_RIDE_MONO = prove
 (`!(grp:G group) P (s:I->bool) x y h h' l l'.
        abc_transport_ride grp P s x y h l /\ h <= h' /\ l <= l'
        ==> abc_transport_ride grp P s x y h' l'`,
  REWRITE_TAC[abc_transport_ride] THEN MESON_TAC[ABC_TRANSPORT_TRIP_MONO]);;

let ABC_TRANSPORT_RIDE_SYMM = prove
 (`!(grp:G group) P (s:I->bool) x y h l.
        abc_transport_ride grp P s x y h l
        ==> abc_transport_ride grp P s y x h l`,
  SIMP_TAC[abc_transport_ride]);;

(* Compose and add the two costs. *)

let ABC_TRANSPORT_RIDE_TRANS = prove
 (`!(grp:G group) P (s:I->bool) x y z h h' l l'.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp /\
                 z i IN group_carrier grp) /\
        abc_transport_ride grp P s x y h l /\
        abc_transport_ride grp P s y z h' l'
        ==> abc_transport_ride grp P s x z (h + h') (l + l')`,
  ASM_SMT_TAC[abc_transport_ride; ABC_TRANSPORT_TRIP_TRANS]);;

(* Reindex both lists independently, or together. *)

let ABC_TRANSPORT_RIDE_REINDEX2 = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l e f.
        FINITE s /\ BIJ e t s /\ BIJ f t s /\
        abc_transport_ride grp P s x y h l
        ==> abc_transport_ride grp P t (x o e) (y o f) h l`,
  ASM_SMT_TAC[abc_transport_ride; ABC_TRANSPORT_TRIP_REINDEX]);;

let ABC_TRANSPORT_RIDE_REINDEX = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l e.
        FINITE s /\ BIJ e t s /\ abc_transport_ride grp P s x y h l
        ==> abc_transport_ride grp P t (x o e) (y o e) h l`,
  SMT_TAC[ABC_TRANSPORT_RIDE_REINDEX2]);;

(* Agreement up to permutation and a small exceptional set. *)

let ABC_TRANSPORT_RIDE_OF_MATCH = prove
 (`!(grp:G group) P (s:I->bool) x y l.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P /\
        abc_transport_match s x y l
        ==> abc_transport_ride grp P s x y (&0) l`,
  REWRITE_TAC[abc_transport_ride] THEN
  MESON_TAC[ABC_TRANSPORT_TRIP_OF_MATCH; ABC_TRANSPORT_MATCH_SYMM]);;

let ABC_TRANSPORT_RIDE_REFL = prove
 (`!(grp:G group) P (s:I->bool) x.
        FINITE s /\ abc_decoder_packet_sys (group_carrier grp) P
        ==> abc_transport_ride grp P s x x (&0) (&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_RIDE_OF_MATCH THEN
  ASM_REWRITE_TAC[abc_transport_match] THEN EXISTS_TAC `I:I->I` THEN
  REWRITE_TAC[PERMUTES_I; I_THM; EMPTY_GSPEC; CARD_CLAUSES] THEN
  REAL_ARITH_TAC);;

(* Batch separate transports, indexed by the first factor of a product. *)

let ABC_TRANSPORT_RIDE_BATCH = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l.
        FINITE s /\ FINITE t /\
        (!i. i IN s
             ==> abc_transport_ride grp P t (\k. x(i,k)) (\k. y(i,k)) h l)
        ==> abc_transport_ride grp P (s CROSS t) x y h l`,
  ASM_SMT_TAC[abc_transport_ride; ABC_TRANSPORT_TRIP_BATCH]);;

(* ------------------------------------------------------------------------- *)
(* Simultaneous left translation.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_TRIP_LEFT_TRANSLATE = prove
 (`!(grp:G group) P (s:I->bool) x y h l g.
        g IN group_carrier grp /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp) /\
        abc_transport_trip grp P s x y h l
        ==> abc_transport_trip grp P s (\i. group_mul grp g (x i))
              (\i. group_mul grp g (y i)) h l`,
  REWRITE_TAC[abc_transport_trip] THEN
  MESON_TAC[ABC_TRANSPORT_GOOD_LEFT_TRANSLATE]);;

let ABC_TRANSPORT_RIDE_LEFT_TRANSLATE = prove
 (`!(grp:G group) P (s:I->bool) x y h l g.
        g IN group_carrier grp /\
        (!i. i IN s
             ==> x i IN group_carrier grp /\ y i IN group_carrier grp) /\
        abc_transport_ride grp P s x y h l
        ==> abc_transport_ride grp P s (\i. group_mul grp g (x i))
              (\i. group_mul grp g (y i)) h l`,
  ASM_SMT_TAC[abc_transport_ride; ABC_TRANSPORT_TRIP_LEFT_TRANSLATE]);;
