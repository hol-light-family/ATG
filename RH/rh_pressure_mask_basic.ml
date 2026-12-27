(* ========================================================================= *)
(* Masks for symmetric-algebra pressures and their profile calculus. A mask  *)
(* has one head clause and a finite family of side clauses (one per row);    *)
(* each clause is a finite nonempty maximum of affine facets; each side      *)
(* clause has a distinguished facet (the row's own pair) with strictly       *)
(* maximal intercept, and the head clause starts strictly below every side   *)
(* clause at the origin.                                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Pairs are real^(2,1)finite_sum (RH/rh_pressure_pl_pair.ml), PL         *)
(*    functions the type pl (RH/rh_pressure_pl_basic.ml); the PL function    *)
(*    of a pair is rh_pair_pl, sup and inf over finite nonempty index sets   *)
(*    are rh_pl_finset_sup and rh_pl_finset_inf (lemmas in                   *)
(*    RH/rh_pressure_pl_fin_sup.ml), finite sums rh_pl_sum, the order        *)
(*    rh_pl_le, evaluation rh_pl_fun.                                        *)
(*  - A mask has three families of indices (rows Y, head facets I, side      *)
(*    facets J y). As for tensor formats (Tensor/tr_basic.ml) they are sets  *)
(*    of the universal index type idx: a mask is an element of the record    *)
(*    type rh_mask (constructor RhMask Ys Is Js row head side, accessors     *)
(*    rh_mask_y, rh_mask_i, rh_mask_j, rh_mask_row, rh_mask_head,            *)
(*    rh_mask_side) with the validity predicate rh_mask_valid (Y, I and      *)
(*    every J y finite, I not empty, and the two conditions on the           *)
(*    intercepts).                                                           *)
(*  - A set X with one more element is the idx format ixoption X (ixnone,    *)
(*    ixsome x) of Tensor/tr_basic.ml: the clauses have the indices          *)
(*    ixoption Y (ixnone for the head clause) and the facets of the side     *)
(*    clause of y the indices ixoption (J y) (ixnone for the row's own       *)
(*    pair). The tap indices are the format                                  *)
(*    rh_mask_tap M = ixsum I (ixsigma Y J) (ixinl i, ixinr of ixpair y j),  *)
(*    with ixcase for definitions by cases.                                  *)
(*  - The side facets, the head profile, the side profiles, the clauses,     *)
(*    the profile, the dummy profile, the tap locations, shifts and          *)
(*    scalings are rh_mask_side_facet, _head_profile, _side_profile,         *)
(*    _clause, _profile, _dummy_profile, _tap_loc, _shift, _scale            *)
(*    (functions of any record; the lemmas assume rh_mask_valid). The pair   *)
(*    with site 0 and intercept c is rh_pair_mk (vec 0) c and pair           *)
(*    arithmetic is vector arithmetic.                                       *)
(*  - The shift and the scaling of a valid mask are valid:                   *)
(*    RH_MASK_SHIFT_VALID and RH_MASK_SCALE_VALID (scale needs 0 < r).       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
needs "RH/rh_pressure_pl_fin_sup.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Masks.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_mask_INDUCT,rh_mask_RECURSION = define_type
 "rh_mask = RhMask (idx->bool) (idx->bool) (idx->idx->bool)
                   (idx->real^(2,1)finite_sum) (idx->real^(2,1)finite_sum)
                   (idx->idx->real^(2,1)finite_sum)";;

let rh_mask_y = define
 `rh_mask_y (RhMask ys is js rw hd sd) = ys`;;

let rh_mask_i = define
 `rh_mask_i (RhMask ys is js rw hd sd) = is`;;

let rh_mask_j = define
 `rh_mask_j (RhMask ys is js rw hd sd) = js`;;

let rh_mask_row = define
 `rh_mask_row (RhMask ys is js rw hd sd) = rw`;;

let rh_mask_head = define
 `rh_mask_head (RhMask ys is js rw hd sd) = hd`;;

let rh_mask_side = define
 `rh_mask_side (RhMask ys is js rw hd sd) = sd`;;

let rh_mask_valid = new_definition
 `rh_mask_valid (M:rh_mask) <=>
    FINITE (rh_mask_y M) /\ FINITE (rh_mask_i M) /\ ~(rh_mask_i M = {}) /\
    (!y. y IN rh_mask_y M ==> FINITE (rh_mask_j M y)) /\
    (!i y. i IN rh_mask_i M /\ y IN rh_mask_y M
           ==> rh_pair_b (rh_mask_head M i) < rh_pair_b (rh_mask_row M y)) /\
    (!y j. y IN rh_mask_y M /\ j IN rh_mask_j M y
           ==> rh_pair_b (rh_mask_side M y j) < rh_pair_b (rh_mask_row M y))`;;

(* ------------------------------------------------------------------------- *)
(* Facets and clause profiles.                                               *)
(* ------------------------------------------------------------------------- *)

let rh_mask_side_facet = new_definition
 `rh_mask_side_facet (M:rh_mask) (y:idx) (oj:idx) =
    if oj = ixnone then rh_mask_row M y
    else rh_mask_side M y (HD (ixlist oj))`;;

let RH_MASK_IXOPTION_LEMMA = prove
 (`(!X. ixnone IN ixoption X) /\
   (!X y. ixsome y IN ixoption X <=> y IN X) /\
   (!X. ~(ixoption X = {})) /\
   (!X. FINITE X ==> FINITE (ixoption X)) /\
   (!X oy. oy IN ixoption X <=> oy = ixnone \/ ?y. y IN X /\ oy = ixsome y)`,
  ASM_SMT_TAC[ixoption; IN_IMAGE; FINITE_INSERT;
    TR_BASIC_IXOPTION_INJ; FINITE_IMAGE]);;

let RH_MASK_SIDE_FACET_NONE = prove
 (`!(M:rh_mask) y. rh_mask_side_facet M y ixnone = rh_mask_row M y`,
  REWRITE_TAC[rh_mask_side_facet]);;

let RH_MASK_SIDE_FACET_SOME = prove
 (`!(M:rh_mask) y j. rh_mask_side_facet M y (ixsome j) = rh_mask_side M y j`,
  ASM_SIMP_TAC[rh_mask_side_facet; TR_BASIC_IXOPTION_INJ; ixsome; ixlist; HD]);;

let rh_mask_head_profile = new_definition
 `rh_mask_head_profile (M:rh_mask) =
    rh_pl_finset_sup (rh_mask_i M) (\i. rh_pair_pl (rh_mask_head M i))`;;

let rh_mask_side_profile = new_definition
 `rh_mask_side_profile (M:rh_mask) (y:idx) =
    rh_pl_finset_sup (ixoption (rh_mask_j M y))
                     (\j. rh_pair_pl (rh_mask_side_facet M y j))`;;

let rh_mask_clause = new_definition
 `rh_mask_clause (M:rh_mask) (oy:idx) =
    if oy = ixnone then rh_mask_head_profile M
    else rh_mask_side_profile M (HD (ixlist oy))`;;

let RH_MASK_CLAUSE_NONE = prove
 (`!M:rh_mask. rh_mask_clause M ixnone = rh_mask_head_profile M`,
  REWRITE_TAC[rh_mask_clause]);;

let RH_MASK_CLAUSE_SOME = prove
 (`!(M:rh_mask) y. rh_mask_clause M (ixsome y) = rh_mask_side_profile M y`,
  ASM_SIMP_TAC[rh_mask_clause; TR_BASIC_IXOPTION_INJ; ixsome; ixlist; HD]);;

let rh_mask_profile = new_definition
 `rh_mask_profile (M:rh_mask) =
    rh_pl_finset_inf (ixoption (rh_mask_y M)) (rh_mask_clause M)`;;

let RH_MASK_PROFILE_LE_HEAD = prove
 (`!M:rh_mask.
        rh_mask_valid M
        ==> rh_pl_le (rh_mask_profile M) (rh_mask_head_profile M)`,
  ASM_SMT_TAC[rh_mask_valid; rh_mask_profile; RH_MASK_CLAUSE_NONE;
    RH_PL_FIN_INF_LE; RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_PROFILE_LE_SIDE = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_le (rh_mask_profile M) (rh_mask_side_profile M y)`,
  ASM_SMT_TAC[rh_mask_valid; rh_mask_profile; RH_MASK_CLAUSE_SOME;
    RH_PL_FIN_INF_LE; RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_HEAD_LE = prove
 (`!(M:rh_mask) i.
        rh_mask_valid M /\ i IN rh_mask_i M
        ==> rh_pl_le (rh_pair_pl (rh_mask_head M i)) (rh_mask_head_profile M)`,
  ASM_SMT_TAC[rh_mask_valid; rh_mask_head_profile; RH_PL_LE_FIN_SUP]);;

let RH_MASK_SIDE_LE = prove
 (`!(M:rh_mask) y j.
        rh_mask_valid M /\ y IN rh_mask_y M /\ j IN rh_mask_j M y
        ==> rh_pl_le (rh_pair_pl (rh_mask_side M y j))
                     (rh_mask_side_profile M y)`,
  REWRITE_TAC[rh_mask_valid] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_mask_side_profile; GSYM RH_MASK_SIDE_FACET_SOME] THEN
  MP_TAC(ISPECL [`ixoption (rh_mask_j (M:rh_mask) y)`;
                 `\j. rh_pair_pl (rh_mask_side_facet (M:rh_mask) y j)`;
                 `ixsome j`] RH_PL_LE_FIN_SUP) THEN
  ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_ROW_LE = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_le (rh_pair_pl (rh_mask_row M y)) (rh_mask_side_profile M y)`,
  REWRITE_TAC[rh_mask_valid] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_mask_side_profile; GSYM RH_MASK_SIDE_FACET_NONE] THEN
  MP_TAC(ISPECL [`ixoption (rh_mask_j (M:rh_mask) y)`;
                 `\j. rh_pair_pl (rh_mask_side_facet (M:rh_mask) y j)`;
                 `ixnone`] RH_PL_LE_FIN_SUP) THEN
  ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA]);;

let RH_MASK_HEAD_PROFILE_LT = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_head_profile M) (vec 0) <
            rh_pair_b (rh_mask_row M y)`,
  ASM_SMT_TAC[rh_mask_valid; rh_mask_head_profile; RH_PL_FIN_SUP_APPLY;
    RH_FIN_SUP_LT_IFF; RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO]);;

let RH_MASK_SIDE_PROFILE_ZERO = prove
 (`!(M:rh_mask) y.
        rh_mask_valid M /\ y IN rh_mask_y M
        ==> rh_pl_fun (rh_mask_side_profile M y) (vec 0) =
            rh_pair_b (rh_mask_row M y)`,
  REWRITE_TAC[rh_mask_valid] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_mask_side_profile; RH_PL_FIN_SUP_APPLY; RH_MASK_IXOPTION_LEMMA;
    RH_PAIR_PL_APPLY; RH_PAIR_APPLY_ZERO; GSYM REAL_LE_ANTISYM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FIN_SUP_LE; RH_MASK_IXOPTION_LEMMA; RH_MASK_SIDE_FACET_NONE;
     RH_MASK_SIDE_FACET_SOME];
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM RH_MASK_SIDE_FACET_NONE] THEN
    MP_TAC(ISPECL [`ixoption (rh_mask_j (M:rh_mask) y)`;
                   `\j. rh_pair_b (rh_mask_side_facet (M:rh_mask) y j)`;
                   `ixnone`] RH_LE_FIN_SUP) THEN
    ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA]]);;

let RH_MASK_PROFILE_ZERO = prove
 (`!M:rh_mask.
        rh_mask_valid M
        ==> rh_pl_fun (rh_mask_profile M) (vec 0) =
            rh_pl_fun (rh_mask_head_profile M) (vec 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_mask_valid]) THEN
  ASM_SIMP_TAC[rh_mask_profile; RH_PL_FIN_INF_APPLY; RH_MASK_IXOPTION_LEMMA;
    GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ixoption (rh_mask_y (M:rh_mask))`;
                   `\oy. rh_pl_fun (rh_mask_clause (M:rh_mask) oy) (vec 0)`;
                   `ixnone`] RH_FIN_INF_LE) THEN
    ASM_SIMP_TAC[RH_MASK_IXOPTION_LEMMA; RH_MASK_CLAUSE_NONE];
    ASM_SMT_TAC[RH_LE_FIN_INF; RH_MASK_IXOPTION_LEMMA; RH_MASK_CLAUSE_NONE;
      RH_MASK_CLAUSE_SOME; RH_MASK_SIDE_PROFILE_ZERO;
      RH_MASK_HEAD_PROFILE_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The dummy integrand, taps, shifts and scalings.                           *)
(* ------------------------------------------------------------------------- *)

let rh_mask_dummy_profile = new_definition
 `rh_mask_dummy_profile (M:rh_mask) =
    rh_pl_add (rh_pl_sub (rh_mask_head_profile M) (rh_mask_profile M))
              (rh_pl_sum (rh_mask_y M)
                 (\y. rh_pl_sub (rh_mask_side_profile M y)
                                (rh_pair_pl (rh_mask_row M y))))`;;

let rh_mask_tap = new_definition
 `rh_mask_tap (M:rh_mask) =
    ixsum (rh_mask_i M) (ixsigma (rh_mask_y M) (rh_mask_j M))`;;

let rh_mask_tap_loc = new_definition
 `rh_mask_tap_loc (M:rh_mask) =
    ixcase (rh_mask_head M) (\q. rh_mask_side M (ixfst q) (ixsnd q))`;;

let RH_MASK_TAP_LOC = prove
 (`(!(M:rh_mask) i. rh_mask_tap_loc M (ixinl i) = rh_mask_head M i) /\
   (!(M:rh_mask) y j.
        rh_mask_tap_loc M (ixinr (ixpair y j)) = rh_mask_side M y j)`,
  REWRITE_TAC[rh_mask_tap_loc; TR_BASIC_IXCASE; TR_BASIC_IXPAIR]);;

let rh_mask_shift = new_definition
 `rh_mask_shift (M:rh_mask) (c:real) =
    RhMask (rh_mask_y M) (rh_mask_i M) (rh_mask_j M)
      (\y. rh_mask_row M y + rh_pair_mk (vec 0) c)
      (\i. rh_mask_head M i + rh_pair_mk (vec 0) c)
      (\y j. rh_mask_side M y j + rh_pair_mk (vec 0) c)`;;

let rh_mask_scale = new_definition
 `rh_mask_scale (M:rh_mask) (r:real) =
    RhMask (rh_mask_y M) (rh_mask_i M) (rh_mask_j M)
      (\y. r % rh_mask_row M y)
      (\i. r % rh_mask_head M i)
      (\y j. r % rh_mask_side M y j)`;;

let RH_MASK_SHIFT_VALID = prove
 (`!(M:rh_mask) c. rh_mask_valid M ==> rh_mask_valid (rh_mask_shift M c)`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_shift; rh_mask_y; rh_mask_i; rh_mask_j;
    rh_mask_row; rh_mask_head; rh_mask_side; RH_PAIR_ADD_B; REAL_LT_RADD]);;

let RH_MASK_SCALE_VALID = prove
 (`!(M:rh_mask) r.
        rh_mask_valid M /\ &0 < r ==> rh_mask_valid (rh_mask_scale M r)`,
  ASM_SIMP_TAC[rh_mask_valid; rh_mask_scale; rh_mask_y; rh_mask_i; rh_mask_j;
    rh_mask_row; rh_mask_head; rh_mask_side; RH_PAIR_SMUL_B; REAL_LT_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A code of the pairs (the points of real^(2,1)finite_sum) as indices.      *)
(* ------------------------------------------------------------------------- *)

let RH_MASK_APPROX_PAIR_CODE = prove
 (`?(enc:real^(2,1)finite_sum->idx) dec. !p. dec (enc p) = p`,
  EXISTS_TAC `\p:real^(2,1)finite_sum.
                Ixl [ixreal (p$1); ixreal (p$2); ixreal (p$3)]` THEN
  REWRITE_TAC[GSYM INJECTIVE_LEFT_INVERSE; TR_BASIC_IDX_INJ;
              TR_BASIC_IXNUM_INJ] THEN
  ASM_SMT_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2]);;
