(* ------------------------------------------------------------------------- *)
(* Uncrossing polygons: a polygon failing fat-noncrossing has a spot, two    *)
(* fat strands on the diagonals of a square of sites a < b < c < d           *)
(* (TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT). For each term of a crossing      *)
(* replacement, new strands along the sides of the square and auxiliary      *)
(* endpoint states give a child polygon of strictly lower energy, whose      *)
(* value is the kernel of the spot contracted with the term                  *)
(* (TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CHILD).                            *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_patch_polygon.ml and   *)
(* Tensor/tr_tensor_diagonal_patch_crossing.ml):                             *)
(* - The quads (four sites in increasing order) are the set                  *)
(*   tr_tensor_diagonal_patch_quad N of tuples (a,b,c,d) with a < b < c < d  *)
(*   < N (like tr_tensor_diagonal_patch_edge N, a set of tuples); the edges  *)
(*   tr_tensor_diagonal_patch_quad_e13 (and likewise for 24, 12, 34, 23, 14) *)
(*   and the sums tr_tensor_diagonal_patch_quad_cross,                       *)
(*   tr_tensor_diagonal_patch_quad_horiz, tr_tensor_diagonal_patch_quad_vert *)
(*   are defined on tuples; the potential inequalities                       *)
(*   (TR_TENSOR_DIAGONAL_PATCH_QUAD_HORIZ_POTENTIAL, _QUAD_VERT_POTENTIAL)   *)
(*   assume membership in the quad set.                                      *)
(* - The joint space of a polygon P is written out:                          *)
(*   tr_tensor_diagonal_patch_joint w s                                      *)
(*   (tr_tensor_diagonal_patch_polygon_omega P). A spot is a define_type     *)
(*   record (q, a, b, c, d, core) of type                                    *)
(*   (A)tr_tensor_diagonal_patch_polygon_spot over the state type A of the   *)
(*   polygon, with validity tr_tensor_diagonal_patch_polygon_spot N w s P k  *)
(*   S: q in tr_tensor_diagonal_patch_quad N, labels below 2 EXP k on the    *)
(*   joint carrier, locality, core a valid web, ok on the joint carrier,     *)
(*   cost for all edge weights.                                              *)
(* - tr_tensor_diagonal_patch_polygon_spot_kernel takes N, P and the spot,   *)
(*   tr_tensor_diagonal_patch_polygon_spot_test takes the spot,              *)
(*   tr_tensor_diagonal_patch_polygon_spot_resolved and                      *)
(*   tr_tensor_diagonal_patch_polygon_spot_weight take the spot and the      *)
(*   term; tr_tensor_diagonal_patch_polygon_spot_linked does not take the    *)
(*   term. The colors and the tuples of a term t are the carriers            *)
(*   tr_tensor_diagonal_patch_polygon_spot_color t (label u CROSS label v)   *)
(*   and tr_tensor_diagonal_patch_polygon_spot_tuple t, of type              *)
(*   (num#num)#(num#num)#(num#num)#(num#num); the sums are isum over         *)
(*   carriers. That a term has width k is                                    *)
(*   tr_tensor_diagonal_crossing_term k t (u + v <= k); that it is small is  *)
(*   tr_tensor_diagonal_crossing_term_small k t B.                           *)
(* - tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t is the product of *)
(*   the space of P and the auxiliary space                                  *)
(*   tr_tensor_diagonal_patch_polygon_spot_aux S t; the joint space of the   *)
(*   new polygon is written out as tr_tensor_diagonal_patch_joint w s of it. *)
(*   tr_tensor_diagonal_patch_polygon_spot_fst and                           *)
(*   tr_tensor_diagonal_patch_polygon_spot_snd are the projections of joint  *)
(*   elements (x,y,r).                                                       *)
(* - TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CHILD: the child polygon is given *)
(*   at state type num (TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM), its value  *)
(*   is stated on the boundary inputs tr_tensor_diagonal_patch_bdy w s.      *)
(* - The hypotheses are explicit: the polygon is valid, the spot is valid,   *)
(*   the term has width k.                                                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 57 of the 58 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_patch_polygon.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Quads of sites.                                                           *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_quad = new_definition
 `tr_tensor_diagonal_patch_quad N =
    {(a,b,c,d) | a,b,c,d | a < b /\ b < c /\ c < d /\ d < N}`;;

let tr_tensor_diagonal_patch_quad_e13 = new_definition
 `tr_tensor_diagonal_patch_quad_e13 (a:num,b:num,c:num,d:num) = (a,c)`;;

let tr_tensor_diagonal_patch_quad_e24 = new_definition
 `tr_tensor_diagonal_patch_quad_e24 (a:num,b:num,c:num,d:num) = (b,d)`;;

let tr_tensor_diagonal_patch_quad_e12 = new_definition
 `tr_tensor_diagonal_patch_quad_e12 (a:num,b:num,c:num,d:num) = (a,b)`;;

let tr_tensor_diagonal_patch_quad_e34 = new_definition
 `tr_tensor_diagonal_patch_quad_e34 (a:num,b:num,c:num,d:num) = (c,d)`;;

let tr_tensor_diagonal_patch_quad_e23 = new_definition
 `tr_tensor_diagonal_patch_quad_e23 (a:num,b:num,c:num,d:num) = (b,c)`;;

let tr_tensor_diagonal_patch_quad_e14 = new_definition
 `tr_tensor_diagonal_patch_quad_e14 (a:num,b:num,c:num,d:num) = (a,d)`;;

let tr_tensor_diagonal_patch_quad_cross = new_definition
 `tr_tensor_diagonal_patch_quad_cross (q:num#num#num#num) (f:num#num->num) =
    f (tr_tensor_diagonal_patch_quad_e13 q) + f (tr_tensor_diagonal_patch_quad_e24 q)`;;

let tr_tensor_diagonal_patch_quad_horiz = new_definition
 `tr_tensor_diagonal_patch_quad_horiz (q:num#num#num#num) (f:num#num->num) =
    f (tr_tensor_diagonal_patch_quad_e12 q) + f (tr_tensor_diagonal_patch_quad_e34 q)`;;

let tr_tensor_diagonal_patch_quad_vert = new_definition
 `tr_tensor_diagonal_patch_quad_vert (q:num#num#num#num) (f:num#num->num) =
    f (tr_tensor_diagonal_patch_quad_e23 q) + f (tr_tensor_diagonal_patch_quad_e14 q)`;;

let TR_TENSOR_DIAGONAL_PATCH_QUAD_HORIZ_INC = prove
 (`!q i. tr_tensor_diagonal_patch_quad_horiz q (tr_tensor_diagonal_patch_inc i) =
         tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_inc i)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_quad_horiz; tr_tensor_diagonal_patch_quad_cross;
    tr_tensor_diagonal_patch_quad_e12; tr_tensor_diagonal_patch_quad_e34; tr_tensor_diagonal_patch_quad_e13;
    tr_tensor_diagonal_patch_quad_e24; tr_tensor_diagonal_patch_inc] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_QUAD_VERT_INC = prove
 (`!q i. tr_tensor_diagonal_patch_quad_vert q (tr_tensor_diagonal_patch_inc i) =
         tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_inc i)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_quad_vert; tr_tensor_diagonal_patch_quad_cross;
    tr_tensor_diagonal_patch_quad_e23; tr_tensor_diagonal_patch_quad_e14; tr_tensor_diagonal_patch_quad_e13;
    tr_tensor_diagonal_patch_quad_e24; tr_tensor_diagonal_patch_inc] THEN ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_QUAD_MEM = prove
 (`!N a b c d. (a,b,c,d) IN tr_tensor_diagonal_patch_quad N <=> a < b /\ b < c /\ c < d /\ d < N`,
  REWRITE_TAC[tr_tensor_diagonal_patch_quad; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_SQUARE_LT = prove
 (`!x y z u. 0 < y /\ 0 < u
             ==> x * (u + y + z) + z * (u + x + y) < (x + y) * (u + z) + (y + z) * (u + x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x + y) * (u + z) + (y + z) * (u + x) = (x * (u + y + z) + z * (u + x + y)) + 2 * y * u`
  SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `l < l + k <=> 0 < k`; LT_MULT] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_QUAD_HORIZ_POTENTIAL = prove
 (`!N q. q IN tr_tensor_diagonal_patch_quad N
         ==> tr_tensor_diagonal_patch_quad_horiz q (tr_tensor_diagonal_patch_potential N) <
             tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_potential N)`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_QUAD_MEM; tr_tensor_diagonal_patch_quad_horiz;
    tr_tensor_diagonal_patch_quad_cross; tr_tensor_diagonal_patch_quad_e12; tr_tensor_diagonal_patch_quad_e34;
    tr_tensor_diagonal_patch_quad_e13; tr_tensor_diagonal_patch_quad_e24; tr_tensor_diagonal_patch_potential] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `a:num`; `b:num`; `c:num`; `d:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `N - (b - a) = (N - (d - a)) + (c - b) + (d - c) /\
                N - (d - c) = (N - (d - a)) + (b - a) + (c - b) /\
                c - a = (b - a) + (c - b) /\ d - b = (c - b) + (d - c) /\
                N - ((b - a) + (c - b)) = (N - (d - a)) + (d - c) /\
                N - ((c - b) + (d - c)) = (N - (d - a)) + (b - a)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_UNCROSS_SQUARE_LT THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_QUAD_VERT_POTENTIAL = prove
 (`!N q. q IN tr_tensor_diagonal_patch_quad N
         ==> tr_tensor_diagonal_patch_quad_vert q (tr_tensor_diagonal_patch_potential N) <
             tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_potential N)`,
  REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_QUAD_MEM; tr_tensor_diagonal_patch_quad_vert;
    tr_tensor_diagonal_patch_quad_cross; tr_tensor_diagonal_patch_quad_e23; tr_tensor_diagonal_patch_quad_e14;
    tr_tensor_diagonal_patch_quad_e13; tr_tensor_diagonal_patch_quad_e24; tr_tensor_diagonal_patch_potential] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `a:num`; `b:num`; `c:num`; `d:num`] THEN STRIP_TAC THEN
  ABBREV_TAC `x = b - a` THEN ABBREV_TAC `y = c - b` THEN ABBREV_TAC `z = d - c` THEN
  ABBREV_TAC `u = N - (d - a)` THEN
  SUBGOAL_THEN `c - a = x + y /\ d - b = y + z /\ d - a = x + y + z /\
                N - y = u + x + z /\ N - (x + y + z) = u /\
                N - (x + y) = u + z /\ N - (y + z) = u + x /\ 0 < x /\ 0 < z /\ 0 < u` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "y"; "z"; "u"] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x + y) * (u + z) + (y + z) * (u + x) = (y * (u + x + z) + (x + y + z) * u) + 2 * x * z`
  SUBST1_TAC THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `l < l + k <=> 0 < k`; LT_MULT] THEN ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_PATCH_QUAD_DROP = prove
 (`!N q k u v.
     q IN tr_tensor_diagonal_patch_quad N /\ u + v <= k
     ==> (u * tr_tensor_diagonal_patch_quad_horiz q (tr_tensor_diagonal_patch_potential N) +
          v * tr_tensor_diagonal_patch_quad_vert q (tr_tensor_diagonal_patch_potential N)) + k <=
         k * tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_potential N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_QUAD_HORIZ_POTENTIAL) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_QUAD_VERT_POTENTIAL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`tr_tensor_diagonal_patch_quad_cross q (tr_tensor_diagonal_patch_potential N)`,`c:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_patch_quad_horiz q (tr_tensor_diagonal_patch_potential N)`,`h:num`) THEN
  SPEC_TAC(`tr_tensor_diagonal_patch_quad_vert q (tr_tensor_diagonal_patch_potential N)`,`w:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?c'. c = SUC c'` (X_CHOOSE_THEN `c':num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `c - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `(u + v) * c' + k` THEN ASM_SMT_TAC[RIGHT_ADD_DISTRIB; LE_ADD2;
    LE_MULT2; MULT_SUC]);;

(* ------------------------------------------------------------------------- *)
(* Spots: two fat diagonal strands.                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_polygon_spot_INDUCT,tr_tensor_diagonal_patch_polygon_spot_RECURSION = define_type
 "tr_tensor_diagonal_patch_polygon_spot =
    tr_tensor_diagonal_patch_polygon_mk_spot (num#num#num#num)
      ((num->num#num)#A->num) ((num->num#num)#A->num)
      ((num->num#num)#A->num) ((num->num#num)#A->num)
      (num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand)";;

let tr_tensor_diagonal_patch_polygon_spot_q = define
 `tr_tensor_diagonal_patch_polygon_spot_q
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = q`;;

let tr_tensor_diagonal_patch_polygon_spot_a = define
 `tr_tensor_diagonal_patch_polygon_spot_a
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = a`;;

let tr_tensor_diagonal_patch_polygon_spot_b = define
 `tr_tensor_diagonal_patch_polygon_spot_b
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = b`;;

let tr_tensor_diagonal_patch_polygon_spot_c = define
 `tr_tensor_diagonal_patch_polygon_spot_c
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = c`;;

let tr_tensor_diagonal_patch_polygon_spot_d = define
 `tr_tensor_diagonal_patch_polygon_spot_d
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = d`;;

let tr_tensor_diagonal_patch_polygon_spot_core = define
 `tr_tensor_diagonal_patch_polygon_spot_core
    (tr_tensor_diagonal_patch_polygon_mk_spot q (a:(num->num#num)#A->num) b c d core) = core`;;

let tr_tensor_diagonal_patch_polygon_spot = new_definition
 `tr_tensor_diagonal_patch_polygon_spot N w s (P:(A)tr_tensor_diagonal_patch_polygon) k
      (S:(A)tr_tensor_diagonal_patch_polygon_spot) <=>
    tr_tensor_diagonal_patch_polygon_spot_q S IN tr_tensor_diagonal_patch_quad N /\
    (!z. z IN tr_tensor_diagonal_patch_space_el
                (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
         ==> tr_tensor_diagonal_patch_polygon_spot_a S z IN tr_tensor_diagonal_crossing_label k /\
             tr_tensor_diagonal_patch_polygon_spot_b S z IN tr_tensor_diagonal_crossing_label k /\
             tr_tensor_diagonal_patch_polygon_spot_c S z IN tr_tensor_diagonal_crossing_label k /\
             tr_tensor_diagonal_patch_polygon_spot_d S z IN tr_tensor_diagonal_crossing_label k) /\
    tr_tensor_diagonal_patch_local
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (FST (tr_tensor_diagonal_patch_polygon_spot_q S)) (tr_tensor_diagonal_patch_polygon_spot_a S) /\
    tr_tensor_diagonal_patch_local
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (FST (SND (tr_tensor_diagonal_patch_polygon_spot_q S))) (tr_tensor_diagonal_patch_polygon_spot_b S) /\
    tr_tensor_diagonal_patch_local
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S)))) (tr_tensor_diagonal_patch_polygon_spot_c S) /\
    tr_tensor_diagonal_patch_local
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S)))) (tr_tensor_diagonal_patch_polygon_spot_d S) /\
    tr_tensor_diagonal_patch_web N
      (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
      (tr_tensor_diagonal_patch_polygon_spot_core S) /\
    (!z. z IN tr_tensor_diagonal_patch_space_el
                (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
         ==> (tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_web P) z <=>
              tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_spot_core S) z /\
              tr_tensor_diagonal_patch_polygon_spot_a S z = tr_tensor_diagonal_patch_polygon_spot_c S z /\
              tr_tensor_diagonal_patch_polygon_spot_b S z = tr_tensor_diagonal_patch_polygon_spot_d S z)) /\
    (!f. tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_web P) f =
         tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_spot_core S) f +
         k * tr_tensor_diagonal_patch_quad_cross (tr_tensor_diagonal_patch_polygon_spot_q S) f)`;;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_EDGE_MEM = prove
 (`!N p. p IN tr_tensor_diagonal_patch_edge N <=> FST p <= SND p /\ SND p < N`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_edge; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k.
     tr_tensor_diagonal_patch_polygon N w s P /\
     ~tr_tensor_diagonal_patch_noncrossing
        (tr_tensor_diagonal_patch_web_fat N (tr_tensor_diagonal_patch_polygon_web P) k)
     ==> ?S. tr_tensor_diagonal_patch_polygon_spot N w s P k S`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_noncrossing; tr_tensor_diagonal_patch_web_fat;
    NOT_FORALL_THM;
    tr_tensor_diagonal_patch_polygon] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon))`;
                 `tr_tensor_diagonal_patch_polygon_web (P:(A)tr_tensor_diagonal_patch_polygon)`; `e:num#num`; `k:num`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(num->num#num)#A->num` (X_CHOOSE_THEN `c1:(num->num#num)#A->num`
    (X_CHOOSE_THEN `V:num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`N:num`; `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon))`;
                 `V:num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand`; `e':num#num`; `k:num`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(num->num#num)#A->num` (X_CHOOSE_THEN `d1:(num->num#num)#A->num`
    (X_CHOOSE_THEN `V':num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_polygon_mk_spot (a,i,b,j) (a1:(num->num#num)#A->num)
                (b1:(num->num#num)#A->num) (c1:(num->num#num)#A->num) (d1:(num->num#num)#A->num)
                (V':num#num->((num->num#num)#A)tr_tensor_diagonal_patch_strand)` THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_polygon_spot; tr_tensor_diagonal_patch_polygon_spot_q;
    tr_tensor_diagonal_patch_polygon_spot_a; tr_tensor_diagonal_patch_polygon_spot_b;
    tr_tensor_diagonal_patch_polygon_spot_c; tr_tensor_diagonal_patch_polygon_spot_d;
    tr_tensor_diagonal_patch_polygon_spot_core; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_QUAD_MEM;
    TR_TENSOR_DIAGONAL_PATCH_UNCROSS_EDGE_MEM; tr_tensor_diagonal_patch_quad_cross;
    tr_tensor_diagonal_patch_quad_e13; tr_tensor_diagonal_patch_quad_e24]);;

let tr_tensor_diagonal_patch_polygon_spot_kernel = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_kernel N (P:(A)tr_tensor_diagonal_patch_polygon)
      (S:(A)tr_tensor_diagonal_patch_polygon_spot) z =
    if tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_spot_core S) z
    then tr_tensor_diagonal_patch_polygon_g P z else &0`;;

let tr_tensor_diagonal_patch_polygon_spot_test = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_test (S:(A)tr_tensor_diagonal_patch_polygon_spot) z =
    if tr_tensor_diagonal_patch_polygon_spot_a S z = tr_tensor_diagonal_patch_polygon_spot_c S z /\
       tr_tensor_diagonal_patch_polygon_spot_b S z = tr_tensor_diagonal_patch_polygon_spot_d S z
    then &1 else (&0:int)`;;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_JOINT_EL = prove
 (`!w s (X:(A)tr_tensor_diagonal_patch_space) x y.
     (x,y) IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_joint w s X) <=>
     x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_space_el X`,
  REWRITE_TAC[tr_tensor_diagonal_patch_joint; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_el; IN_CROSS; TR_TENSOR_DIAGONAL_PATCH_TERMINAL]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_EVAL_TEST = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S x.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_spot N w s P k S /\
     x IN tr_tensor_diagonal_patch_bdy w s
     ==> tr_tensor_diagonal_patch_polygon_eval N P x =
         isum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P))
           (\y. tr_tensor_diagonal_patch_polygon_spot_kernel N P S (x,y) *
                tr_tensor_diagonal_patch_polygon_spot_test S (x,y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_eval] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot_kernel; tr_tensor_diagonal_patch_polygon_spot_test] THEN
  SUBGOAL_THEN `(x:num->num#num,y:A) IN tr_tensor_diagonal_patch_space_el
                  (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_JOINT_EL]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_diagonal_patch_polygon_spot_resolved = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_resolved (S:(A)tr_tensor_diagonal_patch_polygon_spot) t z =
    tr_tensor_diagonal_crossing_term_contract t
      (tr_tensor_diagonal_patch_polygon_spot_a S z) (tr_tensor_diagonal_patch_polygon_spot_b S z)
      (tr_tensor_diagonal_patch_polygon_spot_c S z) (tr_tensor_diagonal_patch_polygon_spot_d S z)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary endpoint states, in square order.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_polygon_spot_color = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_color t =
    tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_u t) CROSS
    tr_tensor_diagonal_crossing_label (tr_tensor_diagonal_crossing_term_v t)`;;

let tr_tensor_diagonal_patch_polygon_spot_tuple = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_tuple t =
    tr_tensor_diagonal_patch_polygon_spot_color t CROSS
    (tr_tensor_diagonal_patch_polygon_spot_color t CROSS
     (tr_tensor_diagonal_patch_polygon_spot_color t CROSS tr_tensor_diagonal_patch_polygon_spot_color t))`;;

let tr_tensor_diagonal_patch_polygon_spot_aux = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_aux (S:(A)tr_tensor_diagonal_patch_polygon_spot) t =
    tr_tensor_diagonal_patch_space_prod
      (tr_tensor_diagonal_patch_space_atom (tr_tensor_diagonal_patch_polygon_spot_color t)
         (FST (tr_tensor_diagonal_patch_polygon_spot_q S)))
      (tr_tensor_diagonal_patch_space_prod
         (tr_tensor_diagonal_patch_space_atom (tr_tensor_diagonal_patch_polygon_spot_color t)
            (FST (SND (tr_tensor_diagonal_patch_polygon_spot_q S))))
         (tr_tensor_diagonal_patch_space_prod
            (tr_tensor_diagonal_patch_space_atom (tr_tensor_diagonal_patch_polygon_spot_color t)
               (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S)))))
            (tr_tensor_diagonal_patch_space_atom (tr_tensor_diagonal_patch_polygon_spot_color t)
               (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S)))))))`;;

(* Constraints on the new strands.                                           *)

let tr_tensor_diagonal_patch_polygon_spot_linked = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_linked (r:(num#num)#(num#num)#(num#num)#(num#num)) <=>
    FST (FST r) = FST (FST (SND r)) /\
    FST (FST (SND (SND r))) = FST (SND (SND (SND r))) /\
    SND (FST (SND r)) = SND (FST (SND (SND r))) /\
    SND (FST r) = SND (SND (SND (SND r)))`;;

let tr_tensor_diagonal_patch_polygon_spot_weight = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_weight (S:(A)tr_tensor_diagonal_patch_polygon_spot) t z
      (r:(num#num)#(num#num)#(num#num)#(num#num)) =
    tr_tensor_diagonal_crossing_term_t1 t (tr_tensor_diagonal_patch_polygon_spot_a S z)
      (FST (FST r)) (SND (FST r)) *
    tr_tensor_diagonal_crossing_term_t2 t (tr_tensor_diagonal_patch_polygon_spot_b S z)
      (FST (FST (SND r))) (SND (FST (SND r))) *
    tr_tensor_diagonal_crossing_term_t3 t (tr_tensor_diagonal_patch_polygon_spot_c S z)
      (FST (FST (SND (SND r)))) (SND (FST (SND (SND r)))) *
    tr_tensor_diagonal_crossing_term_t4 t (tr_tensor_diagonal_patch_polygon_spot_d S z)
      (FST (SND (SND (SND r)))) (SND (SND (SND (SND r))))`;;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ISUM_ISUM = prove
 (`!(s:A->bool) (t:B->bool) f.
     FINITE s /\ FINITE t
     ==> isum s (\x. isum t (\y. f x y)) = isum (s CROSS t) (\p. f (FST p) (SND p))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_ISUM_PRODUCT; GSYM CROSS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CONTRACT = prove
 (`!(S:(A)tr_tensor_diagonal_patch_polygon_spot) t z.
     tr_tensor_diagonal_patch_polygon_spot_resolved S t z =
     isum (tr_tensor_diagonal_patch_polygon_spot_tuple t)
       (\r. if tr_tensor_diagonal_patch_polygon_spot_linked r
            then tr_tensor_diagonal_patch_polygon_spot_weight S t z r else &0)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_patch_polygon_spot_resolved;
    tr_tensor_diagonal_crossing_term_contract; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ISUM_ISUM;
    FINITE_CROSS; tr_tensor_diagonal_crossing_label; FINITE_NUMSEG_LT; GSYM ISUM_RESTRICT_SET] THEN
  MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\p:((num#num)#num)#num.
                ((FST(FST(FST p)),SND p),(FST(FST(FST p)),SND(FST p)),
                 (SND(FST(FST p)),SND(FST p)),(SND(FST(FST p)),SND p))` THEN
  EXISTS_TAC `\r:(num#num)#(num#num)#(num#num)#(num#num).
                (((FST(FST r),FST(FST(SND(SND r)))),SND(FST(SND r))),SND(FST r))` THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; tr_tensor_diagonal_patch_polygon_spot_tuple;
    tr_tensor_diagonal_patch_polygon_spot_color; tr_tensor_diagonal_patch_polygon_spot_linked;
    tr_tensor_diagonal_patch_polygon_spot_weight; tr_tensor_diagonal_crossing_label]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_AUX_CARD = prove
 (`!(S:(A)tr_tensor_diagonal_patch_polygon_spot) k t.
     tr_tensor_diagonal_crossing_term k t
     ==> tr_tensor_diagonal_patch_space (tr_tensor_diagonal_patch_polygon_spot_aux S t) /\
         tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_spot_aux S t) =
         tr_tensor_diagonal_patch_polygon_spot_tuple t /\
         CARD (tr_tensor_diagonal_patch_polygon_spot_tuple t) <= 2 EXP (4 * k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_crossing_term] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_polygon_spot_color t) /\
                CARD (tr_tensor_diagonal_patch_polygon_spot_color t) =
                2 EXP (tr_tensor_diagonal_crossing_term_u t + tr_tensor_diagonal_crossing_term_v t)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[tr_tensor_diagonal_patch_polygon_spot_color; tr_tensor_diagonal_crossing_label;
      FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT; EXP_ADD];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_patch_polygon_spot_aux; TR_TENSOR_DIAGONAL_PATCH_SPACE_PROD;
    TR_TENSOR_DIAGONAL_PATCH_SPACE_ATOM; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_atom; tr_tensor_diagonal_patch_space_el;
    tr_tensor_diagonal_patch_polygon_spot_tuple; CARD_CROSS; FINITE_CROSS; EXP_ADD; LE_EXP]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_WEIGHT_BOUND = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S t B z r.
     tr_tensor_diagonal_patch_polygon_spot N w s P k S /\
     tr_tensor_diagonal_crossing_term k t /\ tr_tensor_diagonal_crossing_term_small k t B /\
     z IN tr_tensor_diagonal_patch_space_el
            (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P)) /\
     r IN tr_tensor_diagonal_patch_polygon_spot_tuple t
     ==> abs (tr_tensor_diagonal_patch_polygon_spot_weight S t z r) <= &2 pow (4 * (B * k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot] THEN STRIP_TAC THEN
  UNDISCH_TAC `r IN tr_tensor_diagonal_patch_polygon_spot_tuple t` THEN
  SPEC_TAC(`r:(num#num)#(num#num)#(num#num)#(num#num)`,`r:(num#num)#(num#num)#(num#num)#(num#num)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_patch_polygon_spot_tuple; tr_tensor_diagonal_patch_polygon_spot_color;
    IN_CROSS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot_weight] THEN
  UNDISCH_TAC `tr_tensor_diagonal_crossing_term_small k t B` THEN
  REWRITE_TAC[tr_tensor_diagonal_crossing_term_small] THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; ARITH_RULE `4 * x = x + x + x + x`; INT_POW_ADD] THEN
  ASM_SMT_TAC[INT_LE_MUL2; INT_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The new polygon.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_patch_polygon_spot_aux_omega = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon)
      (S:(A)tr_tensor_diagonal_patch_polygon_spot) t =
    tr_tensor_diagonal_patch_space_prod (tr_tensor_diagonal_patch_polygon_omega P)
      (tr_tensor_diagonal_patch_polygon_spot_aux S t)`;;

let tr_tensor_diagonal_patch_polygon_spot_fst = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_fst
      (z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)) =
    (FST z,FST (SND z))`;;

let tr_tensor_diagonal_patch_polygon_spot_snd = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_snd
      (z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)) =
    SND (SND z)`;;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_PROJ = prove
 (`!w s (P:(A)tr_tensor_diagonal_patch_polygon) (S:(A)tr_tensor_diagonal_patch_polygon_spot) t.
     tr_tensor_diagonal_patch_preserves
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega P))
       tr_tensor_diagonal_patch_polygon_spot_fst`,
  SIMP_TAC[tr_tensor_diagonal_patch_preserves; tr_tensor_diagonal_patch_joint;
    tr_tensor_diagonal_patch_polygon_spot_aux_omega; tr_tensor_diagonal_patch_space_prod;
    tr_tensor_diagonal_patch_space_el; tr_tensor_diagonal_patch_space_mix;
    tr_tensor_diagonal_patch_polygon_spot_fst; IN_CROSS; FORALL_PAIR_THM]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_AUX_LOCAL = prove
 (`!w s (P:(A)tr_tensor_diagonal_patch_polygon) (S:(A)tr_tensor_diagonal_patch_polygon_spot) t.
     tr_tensor_diagonal_patch_local
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
       (FST (tr_tensor_diagonal_patch_polygon_spot_q S))
       (\z. FST (tr_tensor_diagonal_patch_polygon_spot_snd z)) /\
     tr_tensor_diagonal_patch_local
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
       (FST (SND (tr_tensor_diagonal_patch_polygon_spot_q S)))
       (\z. FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))) /\
     tr_tensor_diagonal_patch_local
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
       (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S))))
       (\z. FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))) /\
     tr_tensor_diagonal_patch_local
       (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
       (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q S))))
       (\z. SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))`,
  REWRITE_TAC[tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_joint;
    tr_tensor_diagonal_patch_polygon_spot_aux_omega; tr_tensor_diagonal_patch_polygon_spot_aux;
    tr_tensor_diagonal_patch_space_prod; tr_tensor_diagonal_patch_space_atom;
    tr_tensor_diagonal_patch_space_mix; tr_tensor_diagonal_patch_polygon_spot_snd] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let tr_tensor_diagonal_patch_polygon_spot_new_kernel = new_definition
 `tr_tensor_diagonal_patch_polygon_spot_new_kernel (P:(A)tr_tensor_diagonal_patch_polygon)
      (S:(A)tr_tensor_diagonal_patch_polygon_spot) t z =
    tr_tensor_diagonal_patch_polygon_g P (tr_tensor_diagonal_patch_polygon_spot_fst z) *
    tr_tensor_diagonal_patch_polygon_spot_weight S t (tr_tensor_diagonal_patch_polygon_spot_fst z)
      (tr_tensor_diagonal_patch_polygon_spot_snd z)`;;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_LOCAL_FACTOR = prove
 (`!(X:(A)tr_tensor_diagonal_patch_space) (Y:(B)tr_tensor_diagonal_patch_space) p i (a:B->num) (c:A->num#num)
    (tt:num->num->num->int).
     tr_tensor_diagonal_patch_preserves X Y p /\ tr_tensor_diagonal_patch_local Y i a /\
     tr_tensor_diagonal_patch_local X i c
     ==> tr_tensor_diagonal_patch_separable X (\z. tt (a (p z)) (FST (c z)) (SND (c z)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_LOCAL_SEPARABLE THEN EXISTS_TAC `i:num` THEN
  MP_TAC(ISPECL [`X:(A)tr_tensor_diagonal_patch_space`; `i:num`; `\z:A. (a:B->num) (p z),(c:A->num#num) z`;
                 `\r:num#num#num. (tt:num->num->num->int) (FST r) (FST (SND r)) (SND (SND r))`]
    TR_TENSOR_DIAGONAL_PATCH_LOCAL_POST) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_LOCAL_PAIR; TR_TENSOR_DIAGONAL_PATCH_LOCAL_PULL]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_SEP = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S t.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_spot N w s P k S
     ==> tr_tensor_diagonal_patch_separable
           (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
           (tr_tensor_diagonal_patch_polygon_spot_new_kernel P S t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_spot] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_PROJ) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_AUX_LOCAL) THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot_new_kernel; tr_tensor_diagonal_patch_polygon_spot_weight] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_PULL];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SEPARABLE_MUL THEN CONJ_TAC) THEN
  W(fun (asl,w) ->
    let tac rd site c tt =
      MP_TAC(ISPECL [`tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon) S t)`;
                     `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon))`;
                     `tr_tensor_diagonal_patch_polygon_spot_fst:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)->(num->num#num)#A`;
                     site; rd; c; tt] TR_TENSOR_DIAGONAL_PATCH_UNCROSS_LOCAL_FACTOR) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC in
    FIRST
     [tac `tr_tensor_diagonal_patch_polygon_spot_a (S:(A)tr_tensor_diagonal_patch_polygon_spot)`
          `FST (tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot))`
          `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (tr_tensor_diagonal_patch_polygon_spot_snd z)`
          `tr_tensor_diagonal_crossing_term_t1 t`;
      tac `tr_tensor_diagonal_patch_polygon_spot_b (S:(A)tr_tensor_diagonal_patch_polygon_spot)`
          `FST (SND (tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot)))`
          `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))`
          `tr_tensor_diagonal_crossing_term_t2 t`;
      tac `tr_tensor_diagonal_patch_polygon_spot_c (S:(A)tr_tensor_diagonal_patch_polygon_spot)`
          `FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot))))`
          `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))`
          `tr_tensor_diagonal_crossing_term_t3 t`;
      tac `tr_tensor_diagonal_patch_polygon_spot_d (S:(A)tr_tensor_diagonal_patch_polygon_spot)`
          `SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot))))`
          `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))`
          `tr_tensor_diagonal_crossing_term_t4 t`]));;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ADD_LOCAL = prove
 (`!N (X:(A)tr_tensor_diagonal_patch_space) W e d (a:A->num) b.
     tr_tensor_diagonal_patch_web N X W /\ e IN tr_tensor_diagonal_patch_edge N /\
     (!x. x IN tr_tensor_diagonal_patch_space_el X
          ==> a x IN tr_tensor_diagonal_crossing_label d /\ b x IN tr_tensor_diagonal_crossing_label d) /\
     tr_tensor_diagonal_patch_local X (FST e) a /\ tr_tensor_diagonal_patch_local X (SND e) b
     ==> ?V. tr_tensor_diagonal_patch_web N X V /\
             (!x. x IN tr_tensor_diagonal_patch_space_el X
                  ==> (tr_tensor_diagonal_patch_web_ok N V x <=> tr_tensor_diagonal_patch_web_ok N W x /\ a x = b x)) /\
             (!f. tr_tensor_diagonal_patch_web_cost N V f = tr_tensor_diagonal_patch_web_cost N W f + d * f e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `X:(A)tr_tensor_diagonal_patch_space`; `W:num#num->(A)tr_tensor_diagonal_patch_strand`;
                 `e:num#num`; `tr_tensor_diagonal_patch_mk_strand d (a:A->num) b`] TR_TENSOR_DIAGONAL_PATCH_WEB_ADD) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_patch_strand; tr_tensor_diagonal_patch_strand_ok; tr_tensor_diagonal_patch_strand_a;
    tr_tensor_diagonal_patch_strand_b; tr_tensor_diagonal_patch_strand_d]);;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_EL = prove
 (`!(P:(A)tr_tensor_diagonal_patch_polygon) (S:(A)tr_tensor_diagonal_patch_polygon_spot) t w s x y r.
     (x,y,r) IN tr_tensor_diagonal_patch_space_el
                  (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t)) <=>
     x IN tr_tensor_diagonal_patch_bdy w s /\ y IN tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P) /\
     r IN tr_tensor_diagonal_patch_polygon_spot_tuple t`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_JOINT_EL; tr_tensor_diagonal_patch_polygon_spot_aux_omega;
    tr_tensor_diagonal_patch_polygon_spot_aux; tr_tensor_diagonal_patch_space_prod; tr_tensor_diagonal_patch_space_atom;
    tr_tensor_diagonal_patch_space_el; IN_CROSS; tr_tensor_diagonal_patch_polygon_spot_tuple]);;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_LOCAL8 = prove
 (`!w s (P:(A)tr_tensor_diagonal_patch_polygon) (S:(A)tr_tensor_diagonal_patch_polygon_spot) t.
     let X = tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t) in
     let q = tr_tensor_diagonal_patch_polygon_spot_q S in
     tr_tensor_diagonal_patch_local X (FST q) (\z. FST (FST (tr_tensor_diagonal_patch_polygon_spot_snd z))) /\
     tr_tensor_diagonal_patch_local X (FST q) (\z. SND (FST (tr_tensor_diagonal_patch_polygon_spot_snd z))) /\
     tr_tensor_diagonal_patch_local X (FST (SND q)) (\z. FST (FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))) /\
     tr_tensor_diagonal_patch_local X (FST (SND q)) (\z. SND (FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))) /\
     tr_tensor_diagonal_patch_local X (FST (SND (SND q)))
       (\z. FST (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))) /\
     tr_tensor_diagonal_patch_local X (FST (SND (SND q)))
       (\z. SND (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))) /\
     tr_tensor_diagonal_patch_local X (SND (SND (SND q)))
       (\z. FST (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))) /\
     tr_tensor_diagonal_patch_local X (SND (SND (SND q)))
       (\z. SND (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))))`,
  REWRITE_TAC[LET_DEF; LET_END_DEF; tr_tensor_diagonal_patch_local; tr_tensor_diagonal_patch_joint;
    tr_tensor_diagonal_patch_polygon_spot_aux_omega; tr_tensor_diagonal_patch_polygon_spot_aux;
    tr_tensor_diagonal_patch_space_prod; tr_tensor_diagonal_patch_space_atom;
    tr_tensor_diagonal_patch_space_mix; tr_tensor_diagonal_patch_polygon_spot_snd] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let tr_tensor_diagonal_patch_uncross_nw_x = `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon) S t)`;;

let tr_tensor_diagonal_patch_uncross_nw_add wprev wnew e dd la lb =
  MP_TAC(ISPECL [`N:num`; tr_tensor_diagonal_patch_uncross_nw_x; wprev; e; dd; la; lb] TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ADD_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_EDGE_MEM] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_EL; tr_tensor_diagonal_patch_polygon_spot_tuple;
        tr_tensor_diagonal_patch_polygon_spot_color; IN_CROSS; tr_tensor_diagonal_patch_polygon_spot_snd] THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN wnew STRIP_ASSUME_TAC)];;

let tr_tensor_diagonal_patch_uncross_nw_ty = `:num#num->((num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num))tr_tensor_diagonal_patch_strand`;;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_NEW_WEB = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S t.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_spot N w s P k S
     ==> ?W. tr_tensor_diagonal_patch_web N
               (tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t)) W /\
             (!z. z IN tr_tensor_diagonal_patch_space_el
                         (tr_tensor_diagonal_patch_joint w s
                            (tr_tensor_diagonal_patch_polygon_spot_aux_omega P S t))
                  ==> (tr_tensor_diagonal_patch_web_ok N W z <=>
                       tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_spot_core S)
                         (tr_tensor_diagonal_patch_polygon_spot_fst z) /\
                       tr_tensor_diagonal_patch_polygon_spot_linked (tr_tensor_diagonal_patch_polygon_spot_snd z))) /\
             (!f. tr_tensor_diagonal_patch_web_cost N W f =
                  tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_spot_core S) f +
                  (tr_tensor_diagonal_crossing_term_u t *
                   tr_tensor_diagonal_patch_quad_horiz (tr_tensor_diagonal_patch_polygon_spot_q S) f +
                   tr_tensor_diagonal_crossing_term_v t *
                   tr_tensor_diagonal_patch_quad_vert (tr_tensor_diagonal_patch_polygon_spot_q S) f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_PROJ) THEN
  MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
    (SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_LOCAL8)) THEN
  SUBGOAL_THEN `?a b c d. tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot) = (a,b,c,d)`
  (REPEAT_TCL CHOOSE_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_QUAD_MEM]) THEN
                                     REWRITE_TAC[th])) THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_quad_horiz; tr_tensor_diagonal_patch_quad_vert;
    tr_tensor_diagonal_patch_quad_e12; tr_tensor_diagonal_patch_quad_e34; tr_tensor_diagonal_patch_quad_e23;
    tr_tensor_diagonal_patch_quad_e14] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon))`;
                 `tr_tensor_diagonal_patch_joint w s (tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon) S t)`;
                 `tr_tensor_diagonal_patch_polygon_spot_core (S:(A)tr_tensor_diagonal_patch_polygon_spot)`;
                 `tr_tensor_diagonal_patch_polygon_spot_fst:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)->(num->num#num)#A`]
    TR_TENSOR_DIAGONAL_PATCH_WEB_PULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  tr_tensor_diagonal_patch_uncross_nw_add `tr_tensor_diagonal_patch_web_pull (tr_tensor_diagonal_patch_polygon_spot_core (S:(A)tr_tensor_diagonal_patch_polygon_spot)) tr_tensor_diagonal_patch_polygon_spot_fst`
     (mk_var("W1",tr_tensor_diagonal_patch_uncross_nw_ty)) `(a:num,b:num)` `tr_tensor_diagonal_crossing_term_u t`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (FST (tr_tensor_diagonal_patch_polygon_spot_snd z))`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))` THEN
  tr_tensor_diagonal_patch_uncross_nw_add (mk_var("W1",tr_tensor_diagonal_patch_uncross_nw_ty)) (mk_var("W2",tr_tensor_diagonal_patch_uncross_nw_ty)) `(c:num,d:num)` `tr_tensor_diagonal_crossing_term_u t`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). FST (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))` THEN
  tr_tensor_diagonal_patch_uncross_nw_add (mk_var("W2",tr_tensor_diagonal_patch_uncross_nw_ty)) (mk_var("W3",tr_tensor_diagonal_patch_uncross_nw_ty)) `(b:num,c:num)` `tr_tensor_diagonal_crossing_term_v t`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). SND (FST (SND (tr_tensor_diagonal_patch_polygon_spot_snd z)))`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). SND (FST (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))` THEN
  tr_tensor_diagonal_patch_uncross_nw_add (mk_var("W3",tr_tensor_diagonal_patch_uncross_nw_ty)) (mk_var("W4",tr_tensor_diagonal_patch_uncross_nw_ty)) `(a:num,d:num)` `tr_tensor_diagonal_crossing_term_v t`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). SND (FST (tr_tensor_diagonal_patch_polygon_spot_snd z))`
     `\z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num). SND (SND (SND (SND (tr_tensor_diagonal_patch_polygon_spot_snd z))))` THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_WEB_OK_PULL; TR_TENSOR_DIAGONAL_PATCH_WEB_COST_PULL;
    tr_tensor_diagonal_patch_polygon_spot_linked]);;

(* Polygon after installing one term of the crossing resolution.            *)

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_TO_NUM = prove
 (`!N w s (Q0:(B)tr_tensor_diagonal_patch_polygon) C k E (F0:(num->num#num)->int).
     tr_tensor_diagonal_patch_polygon N w s Q0 /\ tr_tensor_diagonal_patch_polygon_small N w s Q0 C /\
     tr_tensor_diagonal_patch_polygon_energy N Q0 + k <= E /\
     (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> tr_tensor_diagonal_patch_polygon_eval N Q0 x = F0 x)
     ==> ?Q:(num)tr_tensor_diagonal_patch_polygon.
           tr_tensor_diagonal_patch_polygon N w s Q /\ tr_tensor_diagonal_patch_polygon_small N w s Q C /\
           tr_tensor_diagonal_patch_polygon_energy N Q + k <= E /\
           (!x. x IN tr_tensor_diagonal_patch_bdy w s ==> tr_tensor_diagonal_patch_polygon_eval N Q x = F0 x)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_TO_NUM]);;

let TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ISUM_CROSS = prove
 (`!(s:A->bool) (t:B->bool) g.
     FINITE s /\ FINITE t ==> isum (s CROSS t) g = isum s (\x. isum t (\y. g (x,y)))`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ISUM_ISUM]);;

let TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CHILD = prove
 (`!N w s (P:(A)tr_tensor_diagonal_patch_polygon) k S t C B.
     tr_tensor_diagonal_patch_polygon N w s P /\ tr_tensor_diagonal_patch_polygon_spot N w s P k S /\
     k <= w /\ tr_tensor_diagonal_patch_polygon_small N w s P C /\
     tr_tensor_diagonal_crossing_term k t /\ tr_tensor_diagonal_crossing_term_small k t B
     ==> ?Q:(num)tr_tensor_diagonal_patch_polygon.
           tr_tensor_diagonal_patch_polygon N w s Q /\
           tr_tensor_diagonal_patch_polygon_small N w s Q (C + 4 * B + 4) /\
           tr_tensor_diagonal_patch_polygon_energy N Q + k <= tr_tensor_diagonal_patch_polygon_energy N P /\
           !x. x IN tr_tensor_diagonal_patch_bdy w s
               ==> tr_tensor_diagonal_patch_polygon_eval N Q x =
                   isum (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P))
                     (\y. tr_tensor_diagonal_patch_polygon_spot_kernel N P S (x,y) *
                          tr_tensor_diagonal_patch_polygon_spot_resolved S t (x,y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE
   [tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_spot;
    tr_tensor_diagonal_patch_polygon_small] th)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_NEW_WEB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num#num->((num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num))tr_tensor_diagonal_patch_strand`
    STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(INST_TYPE [`:A#(num#num)#(num#num)#(num#num)#(num#num)`,`:B`] TR_TENSOR_DIAGONAL_PATCH_UNCROSS_TO_NUM) THEN
  EXISTS_TAC `tr_tensor_diagonal_patch_mk_polygon
     (tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon) S t)
     (W:num#num->((num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num))tr_tensor_diagonal_patch_strand)
     (tr_tensor_diagonal_patch_polygon_spot_new_kernel P S t)` THEN
  REWRITE_TAC[tr_tensor_diagonal_patch_polygon; tr_tensor_diagonal_patch_polygon_small;
    tr_tensor_diagonal_patch_polygon_energy; tr_tensor_diagonal_patch_polygon_eval;
    tr_tensor_diagonal_patch_polygon_omega; tr_tensor_diagonal_patch_polygon_web; tr_tensor_diagonal_patch_polygon_g] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_AUX_CARD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega (P:(A)tr_tensor_diagonal_patch_polygon))) /\
                FINITE (tr_tensor_diagonal_patch_polygon_spot_tuple t)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_space]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_spot_aux_omega (P:(A)tr_tensor_diagonal_patch_polygon) S t) =
                tr_tensor_diagonal_patch_space_el (tr_tensor_diagonal_patch_polygon_omega P) CROSS
                tr_tensor_diagonal_patch_polygon_spot_tuple t` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_patch_polygon_spot_aux_omega;
     tr_tensor_diagonal_patch_space_prod;
     tr_tensor_diagonal_patch_space_el];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* space *)
    REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot_aux_omega] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_PATCH_SPACE_PROD THEN ASM_REWRITE_TAC[];
    (* sep *)
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_SEP];
    (* card *)
    ASM_SMT_TAC[CARD_CROSS; LE_TRANS; LE_MULT2; EXP_ADD; LE_EXP; RIGHT_ADD_DISTRIB];
    (* weight *)
    X_GEN_TAC `z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)` THEN
    SUBGOAL_THEN `?(x:num->num#num) (y:A) (r:(num#num)#(num#num)#(num#num)#(num#num)).
                    (z:(num->num#num)#A#(num#num)#(num#num)#(num#num)#(num#num)) = (x,y,r)`
     (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_EL] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_patch_polygon_spot_new_kernel; tr_tensor_diagonal_patch_polygon_spot_fst;
      tr_tensor_diagonal_patch_polygon_spot_snd; INT_ABS_MUL] THEN
    TRANS_TAC INT_LE_TRANS `(&2:int) pow (C * w) * &2 pow (4 * (B * k))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INT_LE_MUL2; TR_TENSOR_DIAGONAL_PATCH_UNCROSS_JOINT_EL;
       TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_WEIGHT_BOUND];
      REWRITE_TAC[GSYM INT_POW_ADD] THEN MATCH_MP_TAC INT_POW_MONO THEN
      CONV_TAC INT_REDUCE_CONV THEN
      SUBGOAL_THEN `B * k <= B * w` MP_TAC THENL [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN ARITH_TAC];
    (* load *)
    GEN_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PATCH_QUAD_HORIZ_INC; TR_TENSOR_DIAGONAL_PATCH_QUAD_VERT_INC] THEN
    TRANS_TAC LE_TRANS `tr_tensor_diagonal_patch_web_cost N (tr_tensor_diagonal_patch_polygon_web (P:(A)tr_tensor_diagonal_patch_polygon)) (tr_tensor_diagonal_patch_inc i)` THEN
    ASM_SMT_TAC[LE_ADD_LCANCEL; RIGHT_ADD_DISTRIB; LE_MULT2; tr_tensor_diagonal_crossing_term];
    (* energy *)
    MP_TAC(ISPECL [`N:num`; `tr_tensor_diagonal_patch_polygon_spot_q (S:(A)tr_tensor_diagonal_patch_polygon_spot)`; `k:num`;
                   `tr_tensor_diagonal_crossing_term_u t`; `tr_tensor_diagonal_crossing_term_v t`]
      TR_TENSOR_DIAGONAL_PATCH_QUAD_DROP) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_crossing_term]; ARITH_TAC];
    (* eval *)
    X_GEN_TAC `x:num->num#num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_ISUM_CROSS] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `!r. r IN tr_tensor_diagonal_patch_polygon_spot_tuple t
                      ==> (tr_tensor_diagonal_patch_web_ok N W (x,y,r) <=>
                           tr_tensor_diagonal_patch_web_ok N (tr_tensor_diagonal_patch_polygon_spot_core (S:(A)tr_tensor_diagonal_patch_polygon_spot)) (x,y) /\
                           tr_tensor_diagonal_patch_polygon_spot_linked r)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PATCH_UNCROSS_AUX_EL; tr_tensor_diagonal_patch_polygon_spot_fst;
        tr_tensor_diagonal_patch_polygon_spot_snd];
      ALL_TAC] THEN
    ASM_SMT_TAC[ISUM_EQ; tr_tensor_diagonal_patch_polygon_spot_kernel;
      tr_tensor_diagonal_patch_polygon_spot_new_kernel;
      tr_tensor_diagonal_patch_polygon_spot_fst; tr_tensor_diagonal_patch_polygon_spot_snd;
        ISUM_LMUL;
      TR_TENSOR_DIAGONAL_PATCH_POLYGON_SPOT_CONTRACT]]);;
