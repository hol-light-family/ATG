(* ========================================================================= *)
(* Transport with flexible indexing, the final interface of section 7.1 of   *)
(* the paper. A shuttle (abc_transport_shuttle, ABC/abc_transport_defs.ml)   *)
(* between two lists carries us between any of their expansions (even-fiber  *)
(* repetitions) of a common length divisible by D. It is built from one      *)
(* ride (ABC_TRANSPORT_SHUTTLE_OF_RIDE) and composed by                      *)
(* ABC_TRANSPORT_SHUTTLE_TRANS and ABC_TRANSPORT_SHUTTLE_TRANS_SAME.         *)
(*                                                                           *)
(* Theorems: ABC_TRANSPORT_RIDE_PULLBACK (a ride repeated in parallel along  *)
(* an even-fiber map; the other laws of rides, such as                       *)
(* ABC_TRANSPORT_RIDE_REFL, are in ABC/abc_transport_ride.ml);               *)
(* ABC_TRANSPORT_SHUTTLE_OF_RIDE, _OF_RIDE_SELF, _OF_MATCH, _REFL            *)
(* (constructing shuttles); ABC_TRANSPORT_SHUTTLE_SYMM, _MONO, _ENLARGE,     *)
(* _TRANS_SAME, _TRANS, _LEFT_TRANSLATE (operations on shuttles).            *)
(*                                                                           *)
(* Encoding (see ABC/abc_transport_defs.ml).                                 *)
(* - That an index set u is not empty is ~(u = {}); the length of a list     *)
(*   indexed by u is CARD u.                                                 *)
(* - Typing hypotheses as in ABC/abc_transport_good.ml.                      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_transport_even_fibers.ml";;
needs "ABC/abc_transport_ride.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Repeat a ride in parallel along an even-fiber map.                        *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_SHUTTLE_RIDE_EQ = prove
 (`!(grp:G group) P (s:I->bool) x x' y y' h l.
        (!i. i IN s ==> x i = x' i /\ y i = y' i)
        ==> (abc_transport_ride grp P s x y h l <=>
             abc_transport_ride grp P s x' y' h l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_transport_ride; abc_transport_trip; abc_transport_good] THEN
  SUBGOAL_THEN
   `!p R g. (abc_transport_leaks p ((P:num->(idx->bool)#(idx->bool)#
                (idx->idx->int)#(G->idx->idx->int)) p) (s:I->bool)
              (\i. group_mul (grp:G group) g (x i))
              (\i. group_mul grp g (y i)) (R:I->I->int) l <=>
             abc_transport_leaks p (P p) s
              (\i. group_mul grp g (x' i)) (\i. group_mul grp g (y' i)) R l) /\
            (abc_transport_leaks p (P p) s
              (\i. group_mul grp g (y i)) (\i. group_mul grp g (x i)) R l <=>
             abc_transport_leaks p (P p) s
              (\i. group_mul grp g (y' i)) (\i. group_mul grp g (x' i)) R l)`
  (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[ABC_TRANSPORT_GOOD_LEAKS_EQ]);;

let ABC_TRANSPORT_RIDE_PULLBACK = prove
 (`!(grp:G group) P (s:I->bool) (t:K->bool) x y h l f.
        FINITE s /\ FINITE t /\ abc_transport_even_fibers t s f /\
        abc_transport_ride grp P s x y h l
        ==> abc_transport_ride grp P t (x o f) (y o f) h l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:K->bool`; `s:I->bool`; `f:K->I`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PROD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`CARD(t:K->bool) DIV CARD(s:I->bool)`,`d:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `e:K->I#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `abc_transport_ride grp P (t:K->bool)
      ((\w:num#I. (x:I->G) (SND w)) o (\j. (SND((e:K->I#num) j),FST(e j))))
      ((\w:num#I. (y:I->G) (SND w)) o (\j. (SND(e j),FST(e j)))) h l`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_RIDE_EQ THEN
    ASM_SIMP_TAC[o_THM]] THEN
  MATCH_MP_TAC ABC_TRANSPORT_RIDE_REINDEX THEN
  EXISTS_TAC `{k:num | k < d} CROSS (s:I->bool)` THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; ABC_TRANSPORT_RIDE_BATCH;
               ETA_AX] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ; IN_CROSS_FST_SND]) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_CROSS; FORALL_PAIR_THM; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`k:num`; `i:I`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i:I,k:num)` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Constructing shuttles.                                                    *)
(* ------------------------------------------------------------------------- *)

(* One pair of equal-length expansions suffices. *)

let ABC_TRANSPORT_SHUTTLE_PERMUTES_BIJ = prove
 (`!(e:A->A) s. e permutes s ==> BIJ e s s`,
  ASM_SMT_TAC[BIJ; INJ; SURJ; PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE;
    PERMUTES_SURJECTIVE]);;

let ABC_TRANSPORT_SHUTTLE_OF_RIDE = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y (u:M->bool) f g h l.
        FINITE s /\ FINITE t /\ FINITE u /\ ~(u = {}) /\
        abc_transport_even_fibers u s f /\ abc_transport_even_fibers u t g /\
        abc_transport_ride grp P u (x o f) (y o g) h l
        ==> abc_transport_shuttle grp P s x t y h l (CARD u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[abc_transport_shuttle] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`];
    MATCH_MP_TAC ABC_TRANSPORT_EVEN_FIBERS_DVD THEN ASM_MESON_TAC[];
    MATCH_MP_TAC ABC_TRANSPORT_EVEN_FIBERS_DVD THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`T0:num->bool`; `f':num->I`; `g':num->K`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`T0:num->bool`; `u:M->bool`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_OF_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:num->M`) THEN
  MP_TAC(ISPECL [`T0:num->bool`; `s:I->bool`; `f':num->I`;
                 `(f:M->I) o (a:num->M)`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PERM) THEN
  MP_TAC(ISPECL [`T0:num->bool`; `t:K->bool`; `g':num->K`;
                 `(g:M->K) o (a:num->M)`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_PERM) THEN
  ASM_SIMP_TAC[ABC_TRANSPORT_EVEN_FIBERS_COMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:num->num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:num->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `abc_transport_ride grp P T0
      ((((x:I->G) o (f:M->I)) o (a:num->M)) o (e1:num->num))
      ((((y:K->G) o (g:M->K)) o a) o (e2:num->num)) h l`
  MP_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_RIDE_REINDEX2;
      ABC_TRANSPORT_SHUTTLE_PERMUTES_BIJ; ABC_TRANSPORT_RIDE_PULLBACK];
    ASM_SMT_TAC[ABC_TRANSPORT_SHUTTLE_RIDE_EQ; o_THM]]);;

(* No expansion needed. *)

let ABC_TRANSPORT_SHUTTLE_OF_RIDE_SELF = prove
 (`!(grp:G group) P (s:I->bool) x w h l.
        FINITE s /\ ~(s = {}) /\ abc_transport_ride grp P s x w h l
        ==> abc_transport_shuttle grp P s x s w h l (CARD s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_OF_RIDE THEN
  MAP_EVERY EXISTS_TAC [`\i:I. i`; `\i:I. i`] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_EVEN_FIBERS_ID; FUN_EQ_THM; o_THM]);;

let ABC_TRANSPORT_SHUTTLE_OF_MATCH = prove
 (`!(grp:G group) P (s:I->bool) x w l.
        FINITE s /\ ~(s = {}) /\
        abc_decoder_packet_sys (group_carrier grp) P /\
        abc_transport_match s x w l
        ==> abc_transport_shuttle grp P s x s w (&0) l (CARD s)`,
  MESON_TAC[ABC_TRANSPORT_SHUTTLE_OF_RIDE_SELF; ABC_TRANSPORT_RIDE_OF_MATCH]);;

let ABC_TRANSPORT_SHUTTLE_REFL = prove
 (`!(grp:G group) P (s:I->bool) x.
        FINITE s /\ ~(s = {}) /\ abc_decoder_packet_sys (group_carrier grp) P
        ==> abc_transport_shuttle grp P s x s x (&0) (&0) (CARD s)`,
  MESON_TAC[ABC_TRANSPORT_SHUTTLE_OF_RIDE_SELF; ABC_TRANSPORT_RIDE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Operations on shuttles.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_TRANSPORT_SHUTTLE_SYMM = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y h l D.
        abc_transport_shuttle grp P s x t y h l D
        ==> abc_transport_shuttle grp P t y s x h l D`,
  REWRITE_TAC[abc_transport_shuttle] THEN
  MESON_TAC[ABC_TRANSPORT_RIDE_SYMM]);;

let ABC_TRANSPORT_SHUTTLE_MONO = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y h h' l l' D.
        abc_transport_shuttle grp P s x t y h l D /\ h <= h' /\ l <= l'
        ==> abc_transport_shuttle grp P s x t y h' l' D`,
  REWRITE_TAC[abc_transport_shuttle] THEN
  MESON_TAC[ABC_TRANSPORT_RIDE_MONO]);;

let ABC_TRANSPORT_SHUTTLE_ENLARGE = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y h l D E.
        abc_transport_shuttle grp P s x t y h l D /\ 0 < E /\ D divides E
        ==> abc_transport_shuttle grp P s x t y h l E`,
  REWRITE_TAC[abc_transport_shuttle] THEN
  MESON_TAC[DIVIDES_TRANS]);;

(* Compose at a fixed length-divisibility parameter. *)

let ABC_TRANSPORT_SHUTTLE_TRANS_SAME = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y (w:M->bool) z h h' l l' D.
        FINITE t /\ abc_decoder_packet_sys (group_carrier grp) P /\
        (!i. i IN s ==> x i IN group_carrier grp) /\
        (!i. i IN t ==> y i IN group_carrier grp) /\
        (!i. i IN w ==> z i IN group_carrier grp) /\
        abc_transport_shuttle grp P s x t y h l D /\
        abc_transport_shuttle grp P t y w z h' l' D
        ==> abc_transport_shuttle grp P s x w z (h + h') (l + l') D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_shuttle] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`T0:num->bool`; `f:num->I`; `g:num->M`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`T0:num->bool`; `t:K->bool`]
         ABC_TRANSPORT_EVEN_FIBERS_EXISTS_OF_DVD) THEN
  ASM_SMT_TAC[DIVIDES_TRANS; ABC_TRANSPORT_RIDE_TRANS;
    abc_transport_even_fibers; o_THM]);;

(* Compose by multiplying length-divisibility parameters. *)

let ABC_TRANSPORT_SHUTTLE_TRANS = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y (w:M->bool) z h h' l l' D E.
        FINITE t /\ abc_decoder_packet_sys (group_carrier grp) P /\
        (!i. i IN s ==> x i IN group_carrier grp) /\
        (!i. i IN t ==> y i IN group_carrier grp) /\
        (!i. i IN w ==> z i IN group_carrier grp) /\
        abc_transport_shuttle grp P s x t y h l D /\
        abc_transport_shuttle grp P t y w z h' l' E
        ==> abc_transport_shuttle grp P s x w z (h + h') (l + l') (D * E)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_TRANS_SAME THEN
  EXISTS_TAC `t:K->bool` THEN EXISTS_TAC `y:K->G` THEN
  ASM_SMT_TAC[abc_transport_shuttle; ABC_TRANSPORT_SHUTTLE_ENLARGE; LT_MULT;
    divides]);;

(* Simultaneous left translation. *)

let ABC_TRANSPORT_SHUTTLE_LEFT_TRANSLATE = prove
 (`!(grp:G group) P (s:I->bool) x (t:K->bool) y h l D a.
        a IN group_carrier grp /\
        (!i. i IN s ==> x i IN group_carrier grp) /\
        (!i. i IN t ==> y i IN group_carrier grp) /\
        abc_transport_shuttle grp P s x t y h l D
        ==> abc_transport_shuttle grp P s (\i. group_mul grp a (x i))
              t (\i. group_mul grp a (y i)) h l D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_shuttle] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`T0:num->bool`; `f:num->I`; `g:num->K`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`T0:num->bool`; `f:num->I`; `g:num->K`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`grp:G group`;
                 `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                         (G->idx->idx->int)`;
                 `T0:num->bool`; `(x:I->G) o (f:num->I)`;
                 `(y:K->G) o (g:num->K)`; `h:real`; `l:real`; `a:G`]
         ABC_TRANSPORT_RIDE_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[o_THM; abc_transport_even_fibers];
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    MATCH_MP_TAC ABC_TRANSPORT_SHUTTLE_RIDE_EQ THEN SIMP_TAC[o_THM]]);;
