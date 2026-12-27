(* ========================================================================= *)
(* Grid routing combinatorics. A triangular grid on the cells of a           *)
(* parallelogram (up triangles, with down triangles across their sides),     *)
(* straight paths along edges in four families (the type                     *)
(* tr_tensor_robust_grid_tag: horizontal, vertical, upper and lower          *)
(* diagonals), discrete integration of path signals into face potentials     *)
(* and rigidity (TR_TENSOR_ROBUST_GRID_INTEGRATE, _RIGID), and the protocol  *)
(* constraints (tr_tensor_robust_grid_valid) relating an input on the up     *)
(* triangles, an output on the paths and auxiliary variables: they are       *)
(* additive (TR_TENSOR_ROBUST_GRID_VALID_SUB), sound on ideal inputs (paired *)
(* outputs, trivial kernel: _VALID_SOUND, _VALID_KER) and complete (every    *)
(* paired output is reached from an ideal input: _VALID_COMPLETE).           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The legs, the sides and the tags are the types                          *)
(*   tr_tensor_robust_grid_leg, _side, _tag (define_type) with constructors  *)
(*   tr_tensor_robust_grid_leg_a, _b, _c; _side_h, _v, _d; _tag_h, _v,       *)
(*   _upper, _lower. That there are finitely many tags is                    *)
(*   TR_TENSOR_ROBUST_GRID_TAG_UNIV and TR_TENSOR_ROBUST_GRID_TAG_FINITE.    *)
(* - Points are num#num; the cells are the set tr_tensor_robust_cell R of    *)
(*   Tensor/tr_tensor_robust_labels.ml; indices are numbers i < n.           *)
(* - The down triangles are the set tr_tensor_robust_grid_down_set R of the  *)
(*   neighbors of the cells; the down triangle across the side s of c is     *)
(*   tr_tensor_robust_grid_neighbor c s (in that set:                        *)
(*   TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN).                                     *)
(* - The paths are the set tr_tensor_robust_grid_line R of pairs (k,t) with  *)
(*   k < R; the functions on them (tr_tensor_robust_grid_line_len,           *)
(*   _line_coord, _line_cell, _line_idx) take R explicitly. The cells of a   *)
(*   path are numbered below its length, its points up to its length.        *)
(* - The abelian group is a group G:A group of Library/grouptheory.ml with   *)
(*   abelian_group G where needed; zero and differences are group_id G,      *)
(*   group_div G x y. Triples are A#A#A with the product group               *)
(*   tr_tensor_robust_grid_tri_group G = prod_group G (prod_group G G);      *)
(*   pairs use prod_group G G.                                               *)
(* - Inputs are functions x:num#num->A#A#A (on the cells), outputs functions *)
(*   z:num->tr_tensor_robust_grid_tag->A#A, auxiliary variables pairs        *)
(*   a = (a1,a2) with a1:num#num->A#A#A (on the down triangles) and          *)
(*   a2:num#tr_tensor_robust_grid_tag->num->A (on the paths and the numbers  *)
(*   up to their length); only their values on these domains matter.         *)
(*   Differences of them are pointwise group_div.                            *)
(* - The theorems assume p IN tr_tensor_robust_grid_line R,                  *)
(*   i < tr_tensor_robust_grid_line_len R p, c IN tr_tensor_robust_cell R,   *)
(*   d IN tr_tensor_robust_grid_down_set R, and values in the group carrier  *)
(*   where group laws are used. TR_TENSOR_ROBUST_GRID_VALID_COMPLETE also    *)
(*   states that its witnesses take values in the carrier.                   *)
(* - That R is not zero is the hypothesis 0 < R;                             *)
(*   tr_tensor_robust_grid_origin = (0,0) needs no hypothesis.               *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 66 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/tr_tensor_robust_labels.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Triangles and sides.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_GRID_LEG_INDUCT,TR_TENSOR_ROBUST_GRID_LEG_RECURSION =
  define_type
   "tr_tensor_robust_grid_leg =
      tr_tensor_robust_grid_leg_a | tr_tensor_robust_grid_leg_b |
      tr_tensor_robust_grid_leg_c";;

let TR_TENSOR_ROBUST_GRID_SIDE_INDUCT,TR_TENSOR_ROBUST_GRID_SIDE_RECURSION =
  define_type
   "tr_tensor_robust_grid_side =
      tr_tensor_robust_grid_side_h | tr_tensor_robust_grid_side_v |
      tr_tensor_robust_grid_side_d";;

let TR_TENSOR_ROBUST_GRID_TAG_INDUCT,TR_TENSOR_ROBUST_GRID_TAG_RECURSION =
  define_type
   "tr_tensor_robust_grid_tag =
      tr_tensor_robust_grid_tag_h | tr_tensor_robust_grid_tag_v |
      tr_tensor_robust_grid_tag_upper | tr_tensor_robust_grid_tag_lower";;

let TR_TENSOR_ROBUST_GRID_TAG_UNIV = prove
 (`(:tr_tensor_robust_grid_tag) =
   {tr_tensor_robust_grid_tag_h, tr_tensor_robust_grid_tag_v,
    tr_tensor_robust_grid_tag_upper, tr_tensor_robust_grid_tag_lower}`,
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN REWRITE_TAC[]);;

let TR_TENSOR_ROBUST_GRID_TAG_FINITE = prove
 (`FINITE(:tr_tensor_robust_grid_tag)`,
  REWRITE_TAC[TR_TENSOR_ROBUST_GRID_TAG_UNIV; FINITE_INSERT; FINITE_EMPTY]);;

let tr_tensor_robust_grid_shift = new_definition
 `tr_tensor_robust_grid_shift (p:num#num) = (FST p,SND p + 1)`;;

let tr_tensor_robust_grid_up = define
 `(!c:num#num. tr_tensor_robust_grid_up c tr_tensor_robust_grid_leg_a =
               (FST c,SND c + 1)) /\
  (!c:num#num. tr_tensor_robust_grid_up c tr_tensor_robust_grid_leg_b =
               (FST c + 1,SND c + 1)) /\
  (!c:num#num. tr_tensor_robust_grid_up c tr_tensor_robust_grid_leg_c =
               (FST c + 1,SND c + 2))`;;

let tr_tensor_robust_grid_neighbor = define
 `(!c:num#num. tr_tensor_robust_grid_neighbor c tr_tensor_robust_grid_side_h =
               c) /\
  (!c:num#num. tr_tensor_robust_grid_neighbor c tr_tensor_robust_grid_side_v =
               (FST c + 1,SND c + 1)) /\
  (!c:num#num. tr_tensor_robust_grid_neighbor c tr_tensor_robust_grid_side_d =
               (FST c,SND c + 1))`;;

let tr_tensor_robust_grid_down_set = new_definition
 `tr_tensor_robust_grid_down_set R =
    {tr_tensor_robust_grid_neighbor c s | c,s | c IN tr_tensor_robust_cell R}`;;

let tr_tensor_robust_grid_down = define
 `(!d:num#num. tr_tensor_robust_grid_down d tr_tensor_robust_grid_leg_a =
               d) /\
  (!d:num#num. tr_tensor_robust_grid_down d tr_tensor_robust_grid_leg_b =
               (FST d,SND d + 1)) /\
  (!d:num#num. tr_tensor_robust_grid_down d tr_tensor_robust_grid_leg_c =
               (FST d + 1,SND d + 1))`;;

let tr_tensor_robust_grid_side_pos = define
 `(!b. tr_tensor_robust_grid_side_pos tr_tensor_robust_grid_side_h b =
       if b then tr_tensor_robust_grid_leg_b else tr_tensor_robust_grid_leg_a) /\
  (!b. tr_tensor_robust_grid_side_pos tr_tensor_robust_grid_side_v b =
       if b then tr_tensor_robust_grid_leg_c else tr_tensor_robust_grid_leg_b) /\
  (!b. tr_tensor_robust_grid_side_pos tr_tensor_robust_grid_side_d b =
       if b then tr_tensor_robust_grid_leg_c else tr_tensor_robust_grid_leg_a)`;;

let tr_tensor_robust_grid_side_neg = define
 `(!b. tr_tensor_robust_grid_side_neg tr_tensor_robust_grid_side_h b =
       if b then tr_tensor_robust_grid_leg_c else tr_tensor_robust_grid_leg_b) /\
  (!b. tr_tensor_robust_grid_side_neg tr_tensor_robust_grid_side_v b =
       if b then tr_tensor_robust_grid_leg_b else tr_tensor_robust_grid_leg_a) /\
  (!b. tr_tensor_robust_grid_side_neg tr_tensor_robust_grid_side_d b =
       if b then tr_tensor_robust_grid_leg_c else tr_tensor_robust_grid_leg_a)`;;

let TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN = prove
 (`!R c s. c IN tr_tensor_robust_cell R
           ==> tr_tensor_robust_grid_neighbor c s IN
               tr_tensor_robust_grid_down_set R`,
  REWRITE_TAC[tr_tensor_robust_grid_down_set; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_ROBUST_GRID_EDGE = prove
 (`!c s b. tr_tensor_robust_grid_up c (tr_tensor_robust_grid_side_pos s b) =
           tr_tensor_robust_grid_down (tr_tensor_robust_grid_neighbor c s)
                                      (tr_tensor_robust_grid_side_neg s b)`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_SIDE_INDUCT; tr_tensor_robust_grid_side_pos;
    tr_tensor_robust_grid_side_neg; tr_tensor_robust_grid_up; tr_tensor_robust_grid_down;
    tr_tensor_robust_grid_neighbor]);;

(* ------------------------------------------------------------------------- *)
(* Paths.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_grid_tag_side = define
 `tr_tensor_robust_grid_tag_side tr_tensor_robust_grid_tag_h =
    tr_tensor_robust_grid_side_h /\
  tr_tensor_robust_grid_tag_side tr_tensor_robust_grid_tag_v =
    tr_tensor_robust_grid_side_v /\
  tr_tensor_robust_grid_tag_side tr_tensor_robust_grid_tag_upper =
    tr_tensor_robust_grid_side_d /\
  tr_tensor_robust_grid_tag_side tr_tensor_robust_grid_tag_lower =
    tr_tensor_robust_grid_side_d`;;

let tr_tensor_robust_grid_line = new_definition
 `tr_tensor_robust_grid_line R =
    {p:num#tr_tensor_robust_grid_tag | FST p < R}`;;

let tr_tensor_robust_grid_line_side = new_definition
 `tr_tensor_robust_grid_line_side (p:num#tr_tensor_robust_grid_tag) =
    tr_tensor_robust_grid_tag_side (SND p)`;;

let tr_tensor_robust_grid_line_len = define
 `(!R k. tr_tensor_robust_grid_line_len R (k,tr_tensor_robust_grid_tag_h) =
         R) /\
  (!R k. tr_tensor_robust_grid_line_len R (k,tr_tensor_robust_grid_tag_v) =
         R) /\
  (!R k. tr_tensor_robust_grid_line_len R
           (k,tr_tensor_robust_grid_tag_upper) = R - k) /\
  (!R k. tr_tensor_robust_grid_line_len R
           (k,tr_tensor_robust_grid_tag_lower) = k)`;;

let tr_tensor_robust_grid_line_coord = define
 `(!R k n. tr_tensor_robust_grid_line_coord R (k,tr_tensor_robust_grid_tag_h) n =
           (n,k)) /\
  (!R k n. tr_tensor_robust_grid_line_coord R (k,tr_tensor_robust_grid_tag_v) n =
           (k + 1,n)) /\
  (!R k n. tr_tensor_robust_grid_line_coord R
             (k,tr_tensor_robust_grid_tag_upper) n = (n,k + n)) /\
  (!R k n. tr_tensor_robust_grid_line_coord R
             (k,tr_tensor_robust_grid_tag_lower) n = ((R - k) + n,n))`;;

let TR_TENSOR_ROBUST_GRID_LINE_BOUNDS = prove
 (`!R p n. p IN tr_tensor_robust_grid_line R /\
           n <= tr_tensor_robust_grid_line_len R p
           ==> FST(tr_tensor_robust_grid_line_coord R p n) <= R /\
               SND(tr_tensor_robust_grid_line_coord R p n) <= R`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
  GEN_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_robust_grid_line_len; tr_tensor_robust_grid_line_coord]);;

let tr_tensor_robust_grid_line_cell = define
 `(!R k i. tr_tensor_robust_grid_line_cell R (k,tr_tensor_robust_grid_tag_h) i =
           (i,k)) /\
  (!R k i. tr_tensor_robust_grid_line_cell R (k,tr_tensor_robust_grid_tag_v) i =
           (k,i)) /\
  (!R k i. tr_tensor_robust_grid_line_cell R
             (k,tr_tensor_robust_grid_tag_upper) i = (i,k + i)) /\
  (!R k i. tr_tensor_robust_grid_line_cell R
             (k,tr_tensor_robust_grid_tag_lower) i = ((R - k) + i,i))`;;

let TR_TENSOR_ROBUST_GRID_LINE_CELL_IN = prove
 (`!R p i. p IN tr_tensor_robust_grid_line R /\
           i < tr_tensor_robust_grid_line_len R p
           ==> tr_tensor_robust_grid_line_cell R p i IN tr_tensor_robust_cell R`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
  GEN_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_grid_line_len; tr_tensor_robust_grid_line_cell;
              tr_tensor_robust_cell; IN_ELIM_PAIR_THM] THEN
  ARITH_TAC);;

let tr_tensor_robust_grid_line_endpoint = new_definition
 `tr_tensor_robust_grid_line_endpoint (i:num) (b:bool) =
    if b then i + 1 else i`;;

let TR_TENSOR_ROBUST_GRID_LINE_STEP = prove
 (`!R p i b.
        p IN tr_tensor_robust_grid_line R /\
        i < tr_tensor_robust_grid_line_len R p
        ==> tr_tensor_robust_grid_shift
              (tr_tensor_robust_grid_line_coord R p
                 (tr_tensor_robust_grid_line_endpoint i b)) =
            tr_tensor_robust_grid_up (tr_tensor_robust_grid_line_cell R p i)
              (tr_tensor_robust_grid_side_pos
                 (tr_tensor_robust_grid_line_side p) b)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
  GEN_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
  REWRITE_TAC[FORALL_BOOL_THM; tr_tensor_robust_grid_line_len;
              tr_tensor_robust_grid_line_coord; tr_tensor_robust_grid_line_cell;
              tr_tensor_robust_grid_line_endpoint; tr_tensor_robust_grid_line_side;
              tr_tensor_robust_grid_tag_side; tr_tensor_robust_grid_side_pos;
              tr_tensor_robust_grid_up; tr_tensor_robust_grid_shift; PAIR_EQ] THEN
  ARITH_TAC);;

let TR_TENSOR_ROBUST_GRID_LINE_COVER = prove
 (`!R c s. c IN tr_tensor_robust_cell R
           ==> ?p i. p IN tr_tensor_robust_grid_line R /\
                     i < tr_tensor_robust_grid_line_len R p /\
                     tr_tensor_robust_grid_line_cell R p i = c /\
                     tr_tensor_robust_grid_line_side p = s`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_cell; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`R:num`; `a:num`; `b:num`] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_SIDE_INDUCT THEN
  REPEAT CONJ_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`(b:num,tr_tensor_robust_grid_tag_h)`; `a:num`];
    MAP_EVERY EXISTS_TAC [`(a:num,tr_tensor_robust_grid_tag_v)`; `b:num`];
    ASM_CASES_TAC `a:num <= b` THENL
     [MAP_EVERY EXISTS_TAC [`(b - a:num,tr_tensor_robust_grid_tag_upper)`;
                            `a:num`];
      MAP_EVERY EXISTS_TAC [`((R + b) - a:num,tr_tensor_robust_grid_tag_lower)`;
                            `b:num`]]] THEN
  REWRITE_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM;
              tr_tensor_robust_grid_line_side;
              tr_tensor_robust_grid_line_len; tr_tensor_robust_grid_line_cell;
              tr_tensor_robust_grid_tag_side; PAIR_EQ] THEN
  ASM_ARITH_TAC);;

let tr_tensor_robust_grid_line_idx = define
 `(!R k. tr_tensor_robust_grid_line_idx R (k,tr_tensor_robust_grid_tag_h) =
         k) /\
  (!R k. tr_tensor_robust_grid_line_idx R (k,tr_tensor_robust_grid_tag_v) =
         k) /\
  (!R k. tr_tensor_robust_grid_line_idx R
           (k,tr_tensor_robust_grid_tag_upper) = R + k) /\
  (!R k. tr_tensor_robust_grid_line_idx R
           (k,tr_tensor_robust_grid_tag_lower) = k)`;;

let TR_TENSOR_ROBUST_GRID_LINE_KEY_INJECTIVE = prove
 (`!R p q. p IN tr_tensor_robust_grid_line R /\
           q IN tr_tensor_robust_grid_line R /\
           tr_tensor_robust_grid_line_side p =
           tr_tensor_robust_grid_line_side q /\
           tr_tensor_robust_grid_line_idx R p = tr_tensor_robust_grid_line_idx R q
           ==> p = q`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
  GEN_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN REPEAT CONJ_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_TAG_INDUCT; tr_tensor_robust_grid_line_side;
    tr_tensor_robust_grid_tag_side; tr_tensor_robust_grid_line_idx]);;

let tr_tensor_robust_grid_intercept = define
 `(!R c. tr_tensor_robust_grid_intercept R c tr_tensor_robust_grid_side_h =
         SND c) /\
  (!R c. tr_tensor_robust_grid_intercept R c tr_tensor_robust_grid_side_v =
         FST c) /\
  (!R c. tr_tensor_robust_grid_intercept R c tr_tensor_robust_grid_side_d =
         (R + SND c) - FST c)`;;

let TR_TENSOR_ROBUST_GRID_LINE_INTERCEPT_CELL = prove
 (`!R p i. p IN tr_tensor_robust_grid_line R /\
           i < tr_tensor_robust_grid_line_len R p
           ==> tr_tensor_robust_grid_intercept R
                 (tr_tensor_robust_grid_line_cell R p i)
                 (tr_tensor_robust_grid_line_side p) =
               tr_tensor_robust_grid_line_idx R p`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
  GEN_TAC THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_TAG_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_robust_grid_line_len; tr_tensor_robust_grid_line_cell;
    tr_tensor_robust_grid_line_side; tr_tensor_robust_grid_tag_side;
    tr_tensor_robust_grid_intercept; tr_tensor_robust_grid_line_idx]);;

(* ------------------------------------------------------------------------- *)
(* Face potentials.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_grid_origin = new_definition
 `tr_tensor_robust_grid_origin = (0,0)`;;

let TR_TENSOR_ROBUST_GRID_ORIGIN_IN = prove
 (`!R. 0 < R ==> tr_tensor_robust_grid_origin IN tr_tensor_robust_cell R`,
  ASM_SIMP_TAC[tr_tensor_robust_grid_origin; tr_tensor_robust_cell; IN_ELIM_PAIR_THM]);;

let TR_TENSOR_ROBUST_GRID_SUM_LT_LEMMA = prove
 (`!(G:A group) g n.
        abelian_group G /\ (!i. g i IN group_carrier G)
        ==> group_sum G {i | i < n + 1} g =
            group_mul G (g n) (group_sum G {i | i < n} g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < n + 1} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]);;

let TR_TENSOR_ROBUST_GRID_SUM_RANGE_LEMMA = prove
 (`!(G:A group) g n m.
        abelian_group G /\ (!i. g i IN group_carrier G) /\ n < m
        ==> group_sum G {i | n <= i /\ i < m} g =
            group_mul G (g n) (group_sum G {i | n + 1 <= i /\ i < m} g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | n <= i /\ i < m} = n INSERT {i | n + 1 <= i /\ i < m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < m}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_ROBUST_GRID_AC_LEMMA = prove
 (`!(G:A group) a b c f.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ f IN group_carrier G
        ==> group_mul G (group_mul G f a) (group_mul G b c) =
            group_mul G (group_mul G a (group_mul G b c)) f /\
            group_mul G a (group_mul G (group_mul G f b) c) =
            group_mul G (group_mul G a (group_mul G b c)) f /\
            group_mul G a (group_mul G b (group_mul G f c)) =
            group_mul G (group_mul G a (group_mul G b c)) f`,
  SMT_TAC[ABELIAN_GROUP_MUL_AC; GROUP_MUL]);;

let TR_TENSOR_ROBUST_GRID_POTENTIAL_LEMMA = prove
 (`!(G:A group) R (f:tr_tensor_robust_grid_side#num->A) Fh Gv Gd c s.
        abelian_group G /\ (!q. f q IN group_carrier G) /\
        (!n. Fh n IN group_carrier G) /\ (!n. Gv n IN group_carrier G) /\
        (!n. Gd n IN group_carrier G) /\
        (!n. Fh (n + 1) = group_mul G (f(tr_tensor_robust_grid_side_h,n)) (Fh n)) /\
        (!n. n < R
             ==> Gv n = group_mul G (f(tr_tensor_robust_grid_side_v,n)) (Gv (n + 1))) /\
        (!n. n < 2 * R
             ==> Gd n = group_mul G (f(tr_tensor_robust_grid_side_d,n)) (Gd (n + 1))) /\
        c IN tr_tensor_robust_cell R
        ==> group_div G
              (group_mul G (Fh (SND c + 1))
                 (group_mul G (Gv (FST c)) (Gd ((R + SND c) - FST c))))
              ((\d. group_mul G (Fh (SND d))
                      (group_mul G (Gv (FST d)) (Gd ((R + SND d) - FST d))))
               (tr_tensor_robust_grid_neighbor c s)) =
            f (s,tr_tensor_robust_grid_intercept R c s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:tr_tensor_robust_grid_side`,`s:tr_tensor_robust_grid_side`) THEN
  SPEC_TAC(`c:num#num`,`c:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_cell; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:num`; `c2:num`] THEN
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_SIDE_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_robust_grid_neighbor; tr_tensor_robust_grid_intercept;
              ABELIAN_GROUP_DIV_EQ; GROUP_MUL; TR_TENSOR_ROBUST_GRID_AC_LEMMA]);;

let TR_TENSOR_ROBUST_GRID_INTEGRATE = prove
 (`!(G:A group) R w.
        abelian_group G /\ 0 < R /\
        (!p. p IN tr_tensor_robust_grid_line R ==> w p IN group_carrier G)
        ==> ?u v. (!c. u c IN group_carrier G) /\
                  (!d. v d IN group_carrier G) /\
                  u tr_tensor_robust_grid_origin = group_id G /\
                  !p i. p IN tr_tensor_robust_grid_line R /\
                        i < tr_tensor_robust_grid_line_len R p
                        ==> group_div G (u (tr_tensor_robust_grid_line_cell R p i))
                              (v (tr_tensor_robust_grid_neighbor
                                    (tr_tensor_robust_grid_line_cell R p i)
                                    (tr_tensor_robust_grid_line_side p))) =
                            w p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f:tr_tensor_robust_grid_side#num->A.
        (!q. f q IN group_carrier G) /\
        (!p. p IN tr_tensor_robust_grid_line R
             ==> f (tr_tensor_robust_grid_line_side p,
                    tr_tensor_robust_grid_line_idx R p) = w p)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\q. if ?p. p IN tr_tensor_robust_grid_line R /\
                 (tr_tensor_robust_grid_line_side p,
                  tr_tensor_robust_grid_line_idx R p) = q
          then (w:num#tr_tensor_robust_grid_tag->A)
                 (@p. p IN tr_tensor_robust_grid_line R /\
                      (tr_tensor_robust_grid_line_side p,
                       tr_tensor_robust_grid_line_idx R p) = q)
          else group_id G` THEN
    ASM_SMT_TAC[GROUP_ID; TR_TENSOR_ROBUST_GRID_LINE_KEY_INJECTIVE];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = \c:num#num.
          group_mul G
           (group_sum G {i | i < SND c + 1}
                      (\i. (f:tr_tensor_robust_grid_side#num->A)
                             (tr_tensor_robust_grid_side_h,i)))
           (group_mul G
             (group_sum G {i | FST c <= i /\ i < R}
                        (\i. f(tr_tensor_robust_grid_side_v,i)))
             (group_sum G {i | (R + SND c) - FST c <= i /\ i < 2 * R}
                        (\i. f(tr_tensor_robust_grid_side_d,i))))` THEN
  ABBREV_TAC
   `V = \d:num#num.
          group_mul G
           (group_sum G {i | i < SND d}
                      (\i. (f:tr_tensor_robust_grid_side#num->A)
                             (tr_tensor_robust_grid_side_h,i)))
           (group_mul G
             (group_sum G {i | FST d <= i /\ i < R}
                        (\i. f(tr_tensor_robust_grid_side_v,i)))
             (group_sum G {i | (R + SND d) - FST d <= i /\ i < 2 * R}
                        (\i. f(tr_tensor_robust_grid_side_d,i))))` THEN
  SUBGOAL_THEN
   `!c s. c IN tr_tensor_robust_cell R
          ==> group_div G ((U:num#num->A) c)
                ((V:num#num->A) (tr_tensor_robust_grid_neighbor c s)) =
              (f:tr_tensor_robust_grid_side#num->A)
                (s,tr_tensor_robust_grid_intercept R c s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["U"; "V"] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_GRID_POTENTIAL_LEMMA)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM; TR_TENSOR_ROBUST_GRID_SUM_LT_LEMMA;
                 TR_TENSOR_ROBUST_GRID_SUM_RANGE_LEMMA];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\c. group_div G ((U:num#num->A) c) (U tr_tensor_robust_grid_origin)`;
    `\d. group_div G ((V:num#num->A) d) (U tr_tensor_robust_grid_origin)`] THEN
  SUBGOAL_THEN `(!c. (U:num#num->A) c IN group_carrier G) /\
                (!d. (V:num#num->A) d IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "V"] THEN SIMP_TAC[GROUP_MUL; GROUP_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(GROUP_RULE
   `!G a b z:A. a IN group_carrier G /\ b IN group_carrier G /\
                z IN group_carrier G
                ==> group_div G (group_div G a z) (group_div G b z) =
                    group_div G a b`) THEN
  ASM_SIMP_TAC[TR_TENSOR_ROBUST_GRID_LINE_CELL_IN;
               TR_TENSOR_ROBUST_GRID_LINE_INTERCEPT_CELL]);;

let TR_TENSOR_ROBUST_GRID_RIGID = prove
 (`!R (u:num#num->A) v.
        0 < R /\
        (!p i. p IN tr_tensor_robust_grid_line R /\
               i < tr_tensor_robust_grid_line_len R p
               ==> u (tr_tensor_robust_grid_line_cell R p i) =
                   v (tr_tensor_robust_grid_neighbor
                        (tr_tensor_robust_grid_line_cell R p i)
                        (tr_tensor_robust_grid_line_side p)))
        ==> (!c. c IN tr_tensor_robust_cell R
                 ==> u c = u tr_tensor_robust_grid_origin) /\
            (!d. d IN tr_tensor_robust_grid_down_set R
                 ==> v d = u tr_tensor_robust_grid_origin)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c s. c IN tr_tensor_robust_cell R
          ==> (u:num#num->A) c = v (tr_tensor_robust_grid_neighbor c s)`
  ASSUME_TAC THENL [ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_LINE_COVER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN tr_tensor_robust_cell R
        ==> (u:num#num->A) c = u tr_tensor_robust_grid_origin`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!j. j < R ==> (u:num#num->A) (0,j) = u (0,0)` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(0,SUC j):num#num`; `tr_tensor_robust_grid_side_h`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(0,j:num)`; `tr_tensor_robust_grid_side_d`]) THEN
      REWRITE_TAC[tr_tensor_robust_cell; IN_ELIM_PAIR_THM;
                  tr_tensor_robust_grid_neighbor; ADD1] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i j. i < R /\ j < R ==> (u:num#num->A) (i,j) = u (0,j)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(SUC i,j:num)`; `tr_tensor_robust_grid_side_d`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(i:num,j:num)`; `tr_tensor_robust_grid_side_v`]) THEN
      REWRITE_TAC[tr_tensor_robust_cell; IN_ELIM_PAIR_THM;
                  tr_tensor_robust_grid_neighbor; ADD1] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_robust_cell; IN_ELIM_PAIR_THM;
                tr_tensor_robust_grid_origin] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_grid_down_set; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Protocol variables.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_grid_tri_group = new_definition
 `tr_tensor_robust_grid_tri_group (G:A group) =
    prod_group G (prod_group G G)`;;

let tr_tensor_robust_grid_leg_read = define
 `(!t:A#A#A. tr_tensor_robust_grid_leg_read tr_tensor_robust_grid_leg_a t =
             FST t) /\
  (!t:A#A#A. tr_tensor_robust_grid_leg_read tr_tensor_robust_grid_leg_b t =
             FST(SND t)) /\
  (!t:A#A#A. tr_tensor_robust_grid_leg_read tr_tensor_robust_grid_leg_c t =
             SND(SND t))`;;

let tr_tensor_robust_grid_diag = new_definition
 `tr_tensor_robust_grid_diag (x:A) = (x,x,x)`;;

let TR_TENSOR_ROBUST_GRID_PROD_DIV_LEMMA = prove
 (`!(G:A group) (H:B group) x y.
        group_div (prod_group G H) x y =
        (group_div G (FST x) (FST y),group_div H (SND x) (SND y))`,
  REWRITE_TAC[FORALL_PAIR_THM; group_div; PROD_GROUP]);;

let TR_TENSOR_ROBUST_GRID_TRI_LEMMA = prove
 (`!(G:A group) x y.
        group_div (tr_tensor_robust_grid_tri_group G) x y =
        (group_div G (FST x) (FST y),
         group_div G (FST(SND x)) (FST(SND y)),
         group_div G (SND(SND x)) (SND(SND y))) /\
        group_id (tr_tensor_robust_grid_tri_group G) =
        (group_id G,group_id G,group_id G) /\
        (x IN group_carrier (tr_tensor_robust_grid_tri_group G) <=>
         FST x IN group_carrier G /\ FST(SND x) IN group_carrier G /\
         SND(SND x) IN group_carrier G)`,
  SMT_TAC[tr_tensor_robust_grid_tri_group; TR_TENSOR_ROBUST_GRID_PROD_DIV_LEMMA;
          PROD_GROUP; IN_CROSS]);;

let TR_TENSOR_ROBUST_GRID_READ_DIAG = prove
 (`!l (x:A). tr_tensor_robust_grid_leg_read l (tr_tensor_robust_grid_diag x) =
             x`,
  MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_LEG_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_grid_leg_read; tr_tensor_robust_grid_diag]);;

let TR_TENSOR_ROBUST_GRID_LEG_READ_SUB = prove
 (`!(G:A group) l x y.
        tr_tensor_robust_grid_leg_read l
          (group_div (tr_tensor_robust_grid_tri_group G) x y) =
        group_div G (tr_tensor_robust_grid_leg_read l x)
                    (tr_tensor_robust_grid_leg_read l y)`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_LEG_INDUCT THEN
  REWRITE_TAC[tr_tensor_robust_grid_leg_read; TR_TENSOR_ROBUST_GRID_TRI_LEMMA]);;

let tr_tensor_robust_grid_diagonal = new_definition
 `tr_tensor_robust_grid_diagonal (t:A#A#A) <=>
    FST t = FST(SND t) /\ FST t = SND(SND t)`;;

let TR_TENSOR_ROBUST_GRID_DIAGONAL_DIAG_FST = prove
 (`!t:A#A#A. tr_tensor_robust_grid_diagonal t
             ==> tr_tensor_robust_grid_diag (FST t) = t`,
  SMT_TAC[tr_tensor_robust_grid_diagonal;
          tr_tensor_robust_grid_diag]);;

let TR_TENSOR_ROBUST_GRID_DIAGONAL_READ = prove
 (`!(t:A#A#A) l. tr_tensor_robust_grid_diagonal t
                 ==> tr_tensor_robust_grid_leg_read l t = FST t`,
  SMT_TAC[TR_TENSOR_ROBUST_GRID_LEG_INDUCT;
          tr_tensor_robust_grid_leg_read; tr_tensor_robust_grid_diagonal]);;

let TR_TENSOR_ROBUST_GRID_DIAGONAL_SUB = prove
 (`!(G:A group) t t'.
        tr_tensor_robust_grid_diagonal t /\ tr_tensor_robust_grid_diagonal t'
        ==> tr_tensor_robust_grid_diagonal
              (group_div (tr_tensor_robust_grid_tri_group G) t t')`,
  SMT_TAC[tr_tensor_robust_grid_diagonal; TR_TENSOR_ROBUST_GRID_TRI_LEMMA]);;

let tr_tensor_robust_grid_ideal = new_definition
 `tr_tensor_robust_grid_ideal R (x:num#num->A#A#A) <=>
    !c. c IN tr_tensor_robust_cell R ==> tr_tensor_robust_grid_diagonal (x c)`;;

let tr_tensor_robust_grid_paired = new_definition
 `tr_tensor_robust_grid_paired R (z:num->tr_tensor_robust_grid_tag->A#A) <=>
    !k t. k < R ==> FST(z k t) = SND(z k t)`;;

let tr_tensor_robust_grid_match = new_definition
 `tr_tensor_robust_grid_match (G:A group) R (x:num#num->A#A#A)
     (a:(num#num->A#A#A)#(num#tr_tensor_robust_grid_tag->num->A))
     (p:num#tr_tensor_robust_grid_tag) (i:num) (b:bool) <=>
    SND a p (tr_tensor_robust_grid_line_endpoint i b) =
    group_div G
      (tr_tensor_robust_grid_leg_read
         (tr_tensor_robust_grid_side_pos (tr_tensor_robust_grid_line_side p) b)
         (x (tr_tensor_robust_grid_line_cell R p i)))
      (tr_tensor_robust_grid_leg_read
         (tr_tensor_robust_grid_side_neg (tr_tensor_robust_grid_line_side p) b)
         (FST a (tr_tensor_robust_grid_neighbor
                   (tr_tensor_robust_grid_line_cell R p i)
                   (tr_tensor_robust_grid_line_side p))))`;;

let tr_tensor_robust_grid_valid = new_definition
 `tr_tensor_robust_grid_valid (G:A group) R (x:num#num->A#A#A)
     (z:num->tr_tensor_robust_grid_tag->A#A)
     (a:(num#num->A#A#A)#(num#tr_tensor_robust_grid_tag->num->A)) <=>
    (FST(x tr_tensor_robust_grid_origin) = group_id G /\
     !p i b. p IN tr_tensor_robust_grid_line R /\
             i < tr_tensor_robust_grid_line_len R p
             ==> tr_tensor_robust_grid_match G R x a p i b) /\
    (!d. d IN tr_tensor_robust_grid_down_set R
         ==> tr_tensor_robust_grid_diagonal (FST a d)) /\
    (!p. p IN tr_tensor_robust_grid_line R
         ==> FST(z (FST p) (SND p)) = SND a p 0 /\
             SND(z (FST p) (SND p)) =
             SND a p (tr_tensor_robust_grid_line_len R p))`;;

(* ------------------------------------------------------------------------- *)
(* Properties of the protocol.                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_GRID_DIV4_LEMMA = prove
 (`!(G:A group) r s r' s'.
        abelian_group G /\ r IN group_carrier G /\ s IN group_carrier G /\
        r' IN group_carrier G /\ s' IN group_carrier G
        ==> group_div G (group_div G r s) (group_div G r' s') =
            group_div G (group_div G r r') (group_div G s s')`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_DIV_EQ_DIV o snd) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(GROUP_RULE
   `!G r s s1:A.
        r IN group_carrier G /\ s IN group_carrier G /\ s1 IN group_carrier G
        ==> group_mul G (group_div G r s) (group_div G s s1) =
            group_div G r s1`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

let TR_TENSOR_ROBUST_GRID_READ_IN_LEMMA = prove
 (`!(G:A group) l t.
        t IN group_carrier (tr_tensor_robust_grid_tri_group G)
        ==> tr_tensor_robust_grid_leg_read l t IN group_carrier G`,
  GEN_TAC THEN MATCH_MP_TAC TR_TENSOR_ROBUST_GRID_LEG_INDUCT THEN
  SIMP_TAC[tr_tensor_robust_grid_leg_read; TR_TENSOR_ROBUST_GRID_TRI_LEMMA]);;

let TR_TENSOR_ROBUST_GRID_VALID_SUB = prove
 (`!(G:A group) R x z a x' z' a'.
        abelian_group G /\
        (!c. c IN tr_tensor_robust_cell R
             ==> x c IN group_carrier (tr_tensor_robust_grid_tri_group G) /\
                 x' c IN group_carrier (tr_tensor_robust_grid_tri_group G)) /\
        (!d. d IN tr_tensor_robust_grid_down_set R
             ==> FST a d IN group_carrier (tr_tensor_robust_grid_tri_group G) /\
                 FST a' d IN group_carrier (tr_tensor_robust_grid_tri_group G)) /\
        tr_tensor_robust_grid_valid G R x z a /\
        tr_tensor_robust_grid_valid G R x' z' a'
        ==> tr_tensor_robust_grid_valid G R
              (\c. group_div (tr_tensor_robust_grid_tri_group G) (x c) (x' c))
              (\k t. group_div (prod_group G G) (z k t) (z' k t))
              ((\d. group_div (tr_tensor_robust_grid_tri_group G)
                      (FST a d) (FST a' d)),
               (\p j. group_div G (SND a p j) (SND a' p j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_robust_grid_valid; tr_tensor_robust_grid_match] THEN
  ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_TRI_LEMMA; GROUP_DIV_REFL; GROUP_ID;
              TR_TENSOR_ROBUST_GRID_LEG_READ_SUB; TR_TENSOR_ROBUST_GRID_DIV4_LEMMA;
              TR_TENSOR_ROBUST_GRID_READ_IN_LEMMA; TR_TENSOR_ROBUST_GRID_LINE_CELL_IN;
              TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN; TR_TENSOR_ROBUST_GRID_DIAGONAL_SUB;
              TR_TENSOR_ROBUST_GRID_PROD_DIV_LEMMA]);;

let TR_TENSOR_ROBUST_GRID_VALID_STEP = prove
 (`!(G:A group) R x z a p i b.
        tr_tensor_robust_grid_valid G R x z a /\
        tr_tensor_robust_grid_ideal R x /\
        p IN tr_tensor_robust_grid_line R /\
        i < tr_tensor_robust_grid_line_len R p
        ==> SND a p (tr_tensor_robust_grid_line_endpoint i b) =
            group_div G (FST(x (tr_tensor_robust_grid_line_cell R p i)))
              (FST(FST a (tr_tensor_robust_grid_neighbor
                            (tr_tensor_robust_grid_line_cell R p i)
                            (tr_tensor_robust_grid_line_side p))))`,
  SMT_TAC[tr_tensor_robust_grid_valid; tr_tensor_robust_grid_ideal;
          tr_tensor_robust_grid_match; TR_TENSOR_ROBUST_GRID_DIAGONAL_READ;
          TR_TENSOR_ROBUST_GRID_LINE_CELL_IN; TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN]);;

let TR_TENSOR_ROBUST_GRID_VALID_SIGNAL = prove
 (`!(G:A group) R x z a p j.
        tr_tensor_robust_grid_valid G R x z a /\
        tr_tensor_robust_grid_ideal R x /\
        p IN tr_tensor_robust_grid_line R /\
        j <= tr_tensor_robust_grid_line_len R p
        ==> SND a p j = FST(z (FST p) (SND p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_tensor_robust_grid_valid];
    ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_VALID_STEP; tr_tensor_robust_grid_line_endpoint]]);;

let TR_TENSOR_ROBUST_GRID_VALID_SOUND = prove
 (`!(G:A group) R x z a.
        tr_tensor_robust_grid_valid G R x z a /\
        tr_tensor_robust_grid_ideal R x
        ==> tr_tensor_robust_grid_paired R z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_robust_grid_paired] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(k:num,t:tr_tensor_robust_grid_tag) IN tr_tensor_robust_grid_line R`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_robust_grid_valid; TR_TENSOR_ROBUST_GRID_VALID_SIGNAL]);;

let TR_TENSOR_ROBUST_GRID_VALID_KER = prove
 (`!(G:A group) R x a.
        0 < R /\
        (!c. c IN tr_tensor_robust_cell R
             ==> x c IN group_carrier (tr_tensor_robust_grid_tri_group G)) /\
        (!d. d IN tr_tensor_robust_grid_down_set R
             ==> FST a d IN group_carrier (tr_tensor_robust_grid_tri_group G)) /\
        tr_tensor_robust_grid_valid G R x (\k t. group_id (prod_group G G)) a /\
        tr_tensor_robust_grid_ideal R x
        ==> (!c. c IN tr_tensor_robust_cell R
                 ==> x c = group_id (tr_tensor_robust_grid_tri_group G)) /\
            (!d. d IN tr_tensor_robust_grid_down_set R
                 ==> FST a d = group_id (tr_tensor_robust_grid_tri_group G)) /\
            (!p j. p IN tr_tensor_robust_grid_line R /\
                   j <= tr_tensor_robust_grid_line_len R p
                   ==> SND a p j = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_ROBUST_GRID_TRI_LEMMA]) THEN
  REWRITE_TAC[TR_TENSOR_ROBUST_GRID_TRI_LEMMA] THEN
  SUBGOAL_THEN
   `!p j. p IN tr_tensor_robust_grid_line R /\
          j <= tr_tensor_robust_grid_line_len R p
          ==> SND (a:(num#num->A#A#A)#(num#tr_tensor_robust_grid_tag->num->A))
                  p j = group_id G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_VALID_SIGNAL; PROD_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:num`; `\c. FST((x:num#num->A#A#A) c)`;
                 `\d. FST(FST (a:(num#num->A#A#A)#
                                 (num#tr_tensor_robust_grid_tag->num->A)) d)`]
         TR_TENSOR_ROBUST_GRID_RIGID) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_ROBUST_GRID_VALID_STEP; tr_tensor_robust_grid_line_endpoint;
                GROUP_DIV_EQ_ID; TR_TENSOR_ROBUST_GRID_LINE_CELL_IN;
                TR_TENSOR_ROBUST_GRID_NEIGHBOR_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_robust_grid_valid; TR_TENSOR_ROBUST_GRID_DIAGONAL_DIAG_FST;
              tr_tensor_robust_grid_ideal; tr_tensor_robust_grid_diag]);;

let TR_TENSOR_ROBUST_GRID_VALID_COMPLETE = prove
 (`!(G:A group) R z.
        abelian_group G /\ 0 < R /\
        (!k t. k < R ==> z k t IN group_carrier (prod_group G G)) /\
        tr_tensor_robust_grid_paired R z
        ==> ?x a. tr_tensor_robust_grid_ideal R x /\
                  tr_tensor_robust_grid_valid G R x z a /\
                  (!c. x c IN group_carrier (tr_tensor_robust_grid_tri_group G)) /\
                  (!d. FST a d IN
                       group_carrier (tr_tensor_robust_grid_tri_group G)) /\
                  (!p j. SND a p j IN group_carrier G)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PROD_GROUP; IN_CROSS_FST_SND]) THEN
  MP_TAC(ISPECL [`G:A group`; `R:num`;
                 `\p:num#tr_tensor_robust_grid_tag.
                    FST((z:num->tr_tensor_robust_grid_tag->A#A) (FST p) (SND p))`]
         TR_TENSOR_ROBUST_GRID_INTEGRATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num#num->A`
    (X_CHOOSE_THEN `v:num#num->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\c:num#num. tr_tensor_robust_grid_diag ((u:num#num->A) c)` THEN
  EXISTS_TAC
   `(\d:num#num. tr_tensor_robust_grid_diag ((v:num#num->A) d)),
    (\(p:num#tr_tensor_robust_grid_tag) (j:num).
       if FST p < R
       then FST((z:num->tr_tensor_robust_grid_tag->A#A) (FST p) (SND p))
       else group_id G)` THEN
  ASM_REWRITE_TAC[tr_tensor_robust_grid_ideal; tr_tensor_robust_grid_valid;
    tr_tensor_robust_grid_match; REWRITE_RULE[tr_tensor_robust_grid_diag]
    TR_TENSOR_ROBUST_GRID_READ_DIAG; tr_tensor_robust_grid_diagonal;
    tr_tensor_robust_grid_diag; TR_TENSOR_ROBUST_GRID_TRI_LEMMA] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM];
    REWRITE_TAC[tr_tensor_robust_grid_line; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_robust_grid_paired];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID]]);;
