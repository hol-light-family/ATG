(* ========================================================================= *)
(* Comparison geometry for families of finite wire metrics. Members of a     *)
(* family satisfy the CAT(0) comparison inequality                           *)
(* (TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT), and a member violating the          *)
(* four-point condition forces every planar metric into the family           *)
(* (TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE). The proof tightens a finite       *)
(* configuration (shortening the distances not prescribed), realizes it in   *)
(* a geodesic space (Tensor/tr_tensor_wire_geometry_realize.ml), identifies  *)
(* the sectors as Euclidean by the shifted crossing law and inner product    *)
(* rigidity (Tensor/tr_shared_spectral_books_rigidity.ml) and glues two      *)
(* sectors along a cevian.                                                   *)
(*                                                                           *)
(*   tr_tensor_wire_geometry_has_plane good       every planar metric is a   *)
(*                                                member of the family       *)
(*   tr_tensor_wire_geometry_sector_laws good a c dd D   the laws of a       *)
(*                                                sector                     *)
(*   tr_tensor_wire_geometry_tight good s c x y d the member d is tight      *)
(*   TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT, _FAMILY_PLANE (the results)         *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_wire_geometry_defs.ml and       *)
(* Tensor/tr_tensor_wire_geometry_realize.ml).                               *)
(* - A family is good:(I->bool)->(I->I->real)->bool on finite nonempty site  *)
(*   sets s of the type I; a member is a distance d:I->I->real with          *)
(*   good s d, its points are the points of s, and the sample of             *)
(*   TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE is taken on a finite nonempty set  *)
(*   t of I.                                                                 *)
(* - TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT and _FAMILY_PLANE (and the lemmas    *)
(*   leading to them) assume INFINITE (:I). The proof realizes a family      *)
(*   member in a geodesic space, which needs unboundedly many inserted       *)
(*   points; a family on a finite type I only constrains site sets up to     *)
(*   the size of I (insertion is impossible once s is all of I) and the      *)
(*   results may fail there. An infinite type I (e.g. idx or num) has site   *)
(*   sets of every finite size, as in                                        *)
(*   Tensor/tr_tensor_wire_geometry_realize.ml.                              *)
(* - tr_tensor_wire_geometry_has_plane good is                               *)
(*   tr_tensor_wire_geometry_local good on the set of all points of real^2   *)
(*   with the distance dist.                                                 *)
(* - tr_tensor_wire_geometry_tight good s c x y d (the base point is named   *)
(*   c: o is a HOL constant) compares d with the members e <= d of the       *)
(*   family agreeing with d at c and on the pair x, y; matrices are          *)
(*   compared on s.                                                          *)
(* - The lemmas (internal), on the plane real^2 with seminorms as in         *)
(*   Tensor/tr_shared_spectral_books_sector.ml and                           *)
(*   Tensor/tr_shared_spectral_books_rigidity.ml:                            *)
(*   TR_TENSOR_WIRE_GEOMETRY_LOCAL_SHIFTED; _LINEAR2_CASES (a linear map of  *)
(*   real^2 is onto or has collinear values), used inside _SECTOR_N;         *)
(*   _PATCH, _SECTOR, _TIGHT_SCALING; _GLUE (its hypothesis                  *)
(*   L <= D s + E s only for s in [0,1]), _TIGHTEN (compactness in the       *)
(*   product topology on s CROSS s) and _COMPARISONS.                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
needs "Tensor/tr_tensor_wire_geometry_realize.ml";;
needs "Tensor/tr_shared_spectral_books_rigidity.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_tensor_wire_geometry_has_plane = new_definition
 `tr_tensor_wire_geometry_has_plane (good:(I->bool)->(I->I->real)->bool) <=>
    tr_tensor_wire_geometry_local good (:real^2) (\x y. dist(x,y))`;;

(* ------------------------------------------------------------------------- *)
(* Sector laws and gluing two sectors (internal).                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_sector_laws = new_definition
 `tr_tensor_wire_geometry_sector_laws (good:(I->bool)->(I->I->real)->bool)
                                      a c dd (D:real->real) <=>
    (!t. &0 <= t /\ t <= &1
         ==> D t pow 2 =
             (&1 - t) * a pow 2 + t * dd pow 2 - t * (&1 - t) * c pow 2) /\
    (~tr_tensor_wire_geometry_has_plane good /\ dd < a + c
     ==> dd pow 2 < a pow 2 + c pow 2)`;;

let TR_TENSOR_WIRE_GEOMETRY_GLUE_LIMIT_LEMMA = prove
 (`!a r. (!s. &0 < s /\ s <= &1 ==> (&1 - s) * a <= r) /\ &0 <= a
         ==> a <= r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (a - r) + a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a - r) / ((a - r) + a)`) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - (a - r) / ((a - r) + a) = a / ((a - r) + a)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < (a - r) + a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `x / y * a = (x * a) / y`; REAL_LE_LDIV_EQ] THEN
  ASM_SMT_TAC[REAL_LT_MUL]);;

let TR_TENSOR_WIRE_GEOMETRY_GLUE = prove
 (`!(good:(I->bool)->(I->I->real)->bool) t L c dx dy D E.
        &0 <= t /\ t <= &1 /\ &0 <= L /\
        tr_tensor_wire_geometry_sector_laws good (t * L) c dx D /\
        tr_tensor_wire_geometry_sector_laws good ((&1 - t) * L) c dy E /\
        (!s. &0 <= s /\ s <= &1 ==> L <= D s + E s)
        ==> c pow 2 <= (&1 - t) * dx pow 2 + t * dy pow 2 -
                       t * (&1 - t) * L pow 2 /\
            (~tr_tensor_wire_geometry_has_plane good
             ==> t * L + c <= dx \/ (&1 - t) * L + c <= dy)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_sector_laws] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `c pow 2 <= (&1 - t) * dx pow 2 + t * dy pow 2 - t * (&1 - t) * L pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_GLUE_LIMIT_LEMMA THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `t * (&1 - t) * L pow 2 <=
      (&1 - t) * (D:real->real) s pow 2 + t * (E:real->real) s pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `t * (&1 - t) * ((D:real->real) s + E s) pow 2` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2];
        MP_TAC(SPEC `(&1 - t) * (D:real->real) s - t * E s` REAL_LE_POW_2) THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(&1 - s) * c pow 2`;
                  `(&1 - t) * dx pow 2 + t * dy pow 2 - t * (&1 - t) * L pow 2`;
                  `s:real`] REAL_LE_LMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[TAUT `p \/ q <=> ~(~p /\ ~q)`; REAL_NOT_LE] THEN STRIP_TAC THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 - t) * dx pow 2 <= (&1 - t) * ((t * L) pow 2 + c pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `t * dy pow 2 < t * (((&1 - t) * L) pow 2 + c pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LMUL]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tightening a finite configuration (internal).                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_tight = new_definition
 `tr_tensor_wire_geometry_tight (good:(I->bool)->(I->I->real)->bool) s c x y
                                (d:I->I->real) <=>
    !e. good s e /\ (!i j. i IN s /\ j IN s ==> e i j <= d i j) /\
        (!i. i IN s ==> e c i = d c i) /\ e x y = d x y
        ==> !i j. i IN s /\ j IN s ==> e i j = d i j`;;

let TR_TENSOR_WIRE_GEOMETRY_CLOSED_IN_COORD_EQ = prove
 (`!(k:K->bool) (Q:K->bool) (v:K->real).
        (!p. Q p ==> p IN k)
        ==> closed_in (product_topology k (\p. euclideanreal))
              {g | g IN topspace(product_topology k (\p. euclideanreal)) /\
                   !p. Q p ==> g p = v p}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{g | g IN topspace(product_topology k (\p:K. euclideanreal)) /\
         !p. Q p ==> g p = (v:K->real) p} =
    INTERS (topspace(product_topology k (\p:K. euclideanreal)) INSERT
            {{g | g IN topspace(product_topology k (\p:K. euclideanreal)) /\
                  g p IN {v p}} | Q p})`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_INSERT; INTERS_GSPEC; IN_SING] THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CLOSED_IN_TOPSPACE;
              FORALL_IN_GSPEC] THEN
  ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_PREIMAGE;
              CONTINUOUS_MAP_PRODUCT_PROJECTION; CLOSED_IN_T1_SING;
              T1_SPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEANREAL]);;

let TR_TENSOR_WIRE_GEOMETRY_TIGHTEN = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d c x y.
        tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d /\ c IN s /\ x IN s /\ y IN s
        ==> ?e. good s e /\ (!i j. i IN s /\ j IN s ==> e i j <= d i j) /\
                (!i. i IN s ==> e c i = d c i) /\ e x y = d x y /\
                tr_tensor_wire_geometry_tight good s c x y e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "congr") (LABEL_TAC "rest")) THEN
  SUBGOAL_THEN
   `!e:I->I->real i j. (good:(I->bool)->(I->I->real)->bool) s e /\
                       i IN s /\ j IN s ==> &0 <= e i j`
  (LABEL_TAC "nonneg") THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG;
                tr_tensor_wire_geometry_wire_laws];
    ALL_TAC] THEN
  ABBREV_TAC `P = (s:I->bool) CROSS s` THEN
  SUBGOAL_THEN `FINITE(P:I#I->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  ABBREV_TAC `top = product_topology (P:I#I->bool) (\p:I#I. euclideanreal)` THEN
  ABBREV_TAC `Q = \p:I#I. (FST p = c /\ SND p IN s) \/ p = (x,y)` THEN
  ABBREV_TAC
   `K = (cartesian_product P
           (\p:I#I. real_interval[&0,(d:I->I->real) (FST p) (SND p)]) INTER
         {g | EXTENSIONAL P g /\
              (good:(I->bool)->(I->I->real)->bool) s
                (\x y. (g:I#I->real)(x,y))}) INTER
        {g | g IN topspace top /\
             !p. (Q:I#I->bool) p ==> g p = d (FST p) (SND p)}` THEN
  SUBGOAL_THEN `compact_in top (K:(I#I->real)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN CONJ_TAC THENL
       [EXPAND_TAC "top" THEN REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN
        DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL_INTERVAL];
        EXPAND_TAC "top" THEN EXPAND_TAC "P" THEN
        ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_FAMILY_CLOSED_IN]];
      EXPAND_TAC "top" THEN
      MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_CLOSED_IN_COORD_EQ THEN
      ASM_SMT_TAC[IN_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (top,euclideanreal) (\g:I#I->real. sum P g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:I#I` THEN DISCH_TAC THEN EXPAND_TAC "top" THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e0:I->I->real.
        (good:(I->bool)->(I->I->real)->bool) s e0 /\
        (!i j. i IN s /\ j IN s ==> e0 i j <= d i j) /\
        (!i. i IN s ==> e0 c i = d c i) /\ e0 x y = d x y
        ==> RESTRICTION P (\p:I#I. e0 (FST p) (SND p)) IN K`
  (LABEL_TAC "inK") THENL
   [X_GEN_TAC `e0:I->I->real` THEN STRIP_TAC THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CROSS; IN_REAL_INTERVAL];
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_SMT_TAC[RESTRICTION; IN_CROSS];
      ASM_SMT_TAC[TOPSPACE_PRODUCT_TOPOLOGY; RESTRICTION_IN_CARTESIAN_PRODUCT;
        o_THM; TOPSPACE_EUCLIDEANREAL];
      ASM_SMT_TAC[RESTRICTION; IN_CROSS]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\g:I#I->real. sum P g) K` REAL_COMPACT_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[real_compact_def; IMAGE_EQ_EMPTY; IMAGE_COMPACT_IN];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:I#I->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min"))) THEN
  UNDISCH_TAC `(g0:I#I->real) IN K` THEN EXPAND_TAC "K" THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  EXPAND_TAC "Q" THEN EXPAND_TAC "P" THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_REAL_INTERVAL; PAIR_EQ] THEN
  STRIP_TAC THEN
  EXISTS_TAC `\i j. (g0:I#I->real)(i,j)` THEN
  REMOVE_THEN "congr" (K ALL_TAC) THEN REMOVE_THEN "rest" (K ALL_TAC) THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_tight] THEN
  X_GEN_TAC `e1:I->I->real` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:I` (X_CHOOSE_THEN `j0:I` STRIP_ASSUME_TAC)) THEN
  USE_THEN "inK" (MP_TAC o SPEC `e1:I->I->real`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `sum P (RESTRICTION P (\p:I#I. (e1:I->I->real) (FST p) (SND p))) <
    sum P (g0:I#I->real)`
  MP_TAC THENL
   [MATCH_MP_TAC SUM_LT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; RESTRICTION];
      EXISTS_TAC `(i0:I,j0:I)` THEN ASM_SMT_TAC[IN_CROSS; RESTRICTION; FST;
        SND]];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_SEMINORM_NEG = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm ==> !x. nrm(--x) = nrm x`,
  REWRITE_TAC[tr_shared_spectral_books_seminorm] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `--x:real^N = --(&1) % x`; REAL_ABS_NEG;
    REAL_ABS_NUM; REAL_MUL_LID]);;

let TR_TENSOR_WIRE_GEOMETRY_SEMINORM_TWICE = prove
 (`!nrm:real^N->real.
        tr_shared_spectral_books_seminorm nrm
        ==> !x. nrm(x - --x) = &2 * nrm x`,
  REWRITE_TAC[tr_shared_spectral_books_seminorm] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `x - --x:real^N = &2 % x`; REAL_ABS_NUM]);;

let TR_TENSOR_WIRE_GEOMETRY_LOCAL_SHIFTED = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (nrm:real^2->real).
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_shared_spectral_books_seminorm nrm /\
        tr_tensor_wire_geometry_local good (:real^2) (\u v. nrm(u - v))
        ==> tr_shared_spectral_books_shifted_crossing_cost nrm`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_WIRE_GEOMETRY_SEMINORM_NEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_TENSOR_WIRE_GEOMETRY_SEMINORM_TWICE) THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`; `(:real^2)`;
                 `\u v:real^2. (nrm:real^2->real)(u - v)`]
    TR_TENSOR_WIRE_GEOMETRY_LOCAL_LAWS) THEN
  ASM_REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[tr_shared_spectral_books_shifted_crossing_cost] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`; `t:real`; `u:real`; `dl:real`;
                       `p:real^2`; `m:real^2`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:real^2`; `--x:real^2`; `y:real^2`; `--y:real^2`; `t:real`; `u:real`;
    `dl:real`; `p:real^2`; `--p:real^2`; `m:real^2`; `--m:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(nrm:real^2->real)(--x - --p) = nrm(x - p) /\
    nrm(--y - --p) = nrm(y - p) /\
    nrm(--x - --m) = nrm(x - m) /\
    nrm(y - --m) = nrm(--y - m)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[VECTOR_ARITH `--x - --p:real^2 = --(x - p)`;
      VECTOR_ARITH `y - --m:real^2 = --(--y - m)`];
    REAL_ARITH_TAC]);;

let TR_TENSOR_WIRE_GEOMETRY_LINEAR2_CASES = prove
 (`!l:real^2->real^2.
        linear l
        ==> (?l'. !x. l(l' x) = x) \/
            (!u w. abs(l u dot l w) = norm(l u) * norm(l w))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `det(matrix(l:real^2->real^2)) = &0` THENL
   [DISJ2_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[NORM_CAUCHY_SCHWARZ_EQUAL; COLLINEAR_3_2D; VEC_COMPONENT;
      REAL_SUB_RZERO] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP MATRIX_WORKS th)]) THEN
    SIMP_TAC[MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH; DOT_2] THEN
    UNDISCH_TAC `det(matrix(l:real^2->real^2)) = &0` THEN
    REWRITE_TAC[DET_2] THEN CONV_TAC REAL_RING;
    DISJ1_TAC THEN
    EXISTS_TAC `\x:real^2. matrix_inv(matrix(l:real^2->real^2)) ** x` THEN
    ASM_SMT_TAC[MATRIX_WORKS; MATRIX_VECTOR_MUL_ASSOC; INVERTIBLE_DET_NZ;
                MATRIX_INV; MATRIX_VECTOR_MUL_LID]]);;

let TR_TENSOR_WIRE_GEOMETRY_SECTOR_N = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (nrm:real^2->real) x y D.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_shared_spectral_books_seminorm nrm /\
        tr_tensor_wire_geometry_local good (:real^2) (\u v. nrm(u - v)) /\
        (!t. &0 <= t /\ t <= &1 ==> D t = nrm(x - t % y))
        ==> tr_tensor_wire_geometry_sector_laws good
              (nrm x) (nrm y) (nrm(x - y)) D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `nrm:real^2->real`
    TR_SHARED_SPECTRAL_BOOKS_SHIFTED_CROSSING_COST_INNER_PRODUCT_SPACE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOCAL_SHIFTED]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real^2->real^2` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_wire_geometry_sector_laws] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[LINEAR_SUB; LINEAR_CMUL;
      NORM_POW_2] THEN
    ASM_SMT_TAC[DOT_RSUB; DOT_RMUL; DOT_SYM];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_LINEAR2_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `tr_tensor_wire_geometry_has_plane (good:(I->bool)->(I->I->real)->bool)`
    MP_TAC THENL
     [REWRITE_TAC[tr_tensor_wire_geometry_has_plane;
                  tr_tensor_wire_geometry_local; IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`tt:I->bool`; `p:I->real^2`] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `tr_tensor_wire_geometry_local (good:(I->bool)->(I->I->real)->bool)
          (:real^2) (\u v. nrm(u - v))` THEN
      REWRITE_TAC[tr_tensor_wire_geometry_local; IN_UNIV] THEN
      DISCH_THEN(MP_TAC o SPECL
        [`tt:I->bool`; `\i:I. (l':real^2->real^2) (p i)`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull; LINEAR_SUB; dist];
      ASM_REWRITE_TAC[]];
    UNDISCH_TAC `(nrm:real^2->real)(x - y) < nrm x + nrm y` THEN
    ASM_SIMP_TAC[LINEAR_SUB] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `norm((l:real^2->real^2) x - l y)`;
                  `norm((l:real^2->real^2) x) + norm((l:real^2->real^2) y)`]
      REAL_POW_LT2) THEN
    ASM_SMT_TAC[NORM_POS_LE; NORM_POW_2; DOT_RSUB; DOT_SYM]]);;

let TR_TENSOR_WIRE_GEOMETRY_PATCH = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (m:A metric) H nrm C.
        tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_local good (mspace m) (\u v. mdist m (u,v)) /\
        tr_shared_spectral_books_seminorm nrm /\ ~(interior C = {}) /\
        (!p. p IN C ==> H p IN mspace m) /\
        (!p q. p IN C /\ q IN C ==> mdist m (H p,H q) = nrm(p - q))
        ==> tr_tensor_wire_geometry_local good (:real^2) (\u v. nrm(u - v))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_wire_geometry_local; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`tt:I->bool`; `p:I->real^2`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `z:real^2` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_INTERIOR]) THEN
  DISCH_THEN(X_CHOOSE_THEN `del:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?B. &0 < B /\ !i. i IN tt ==> norm((p:I->real^2) i) <= B`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (p:I->real^2) tt` FINITE_IMP_BOUNDED) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; BOUNDED_POS; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `r = del / (&2 * B)` THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN tt ==> z + r % (p:I->real^2) i IN C` ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_BALL; NORM_ARITH `dist(z:real^N,z + y) = norm y`;
                NORM_MUL] THEN
    TRANS_TAC REAL_LET_TRANS `r * B` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      EXPAND_TAC "r" THEN
      ASM_SIMP_TAC[REAL_FIELD `&0 < B ==> del / (&2 * B) * B = del / &2`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [tr_tensor_wire_geometry_local]) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`tt:I->bool`; `\i:I. (H:real^2->A)(z + r % p i)`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "congr")
    (MP_TAC o el 2 o CONJUNCTS)) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`tt:I->bool`;
     `tr_tensor_wire_geometry_distance_pull (\u v. mdist m (u,v))
        (\i:I. (H:real^2->A)(z + r % p i))`;
     `inv r`]) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN DISCH_TAC THEN
  USE_THEN "congr" MATCH_MP_TAC THEN
  EXISTS_TAC
   `\x y. inv r *
          tr_tensor_wire_geometry_distance_pull (\u v. mdist m (u,v))
            (\i:I. (H:real^2->A)(z + r % p i)) x y` THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_distance_pull;
    VECTOR_ARITH `(z + r % a) - (z + r % b):real^2 = r % (a - b)`] THEN
  UNDISCH_TAC `tr_shared_spectral_books_seminorm (nrm:real^2->real)` THEN
  REWRITE_TAC[tr_shared_spectral_books_seminorm] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; REAL_MUL_ASSOC;
               REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

let TR_TENSOR_WIRE_GEOMETRY_VECTOR2_ARITH = prove
 (`(!a b c d. vector[a;b] - vector[c;d]:real^2 = vector[a - c;b - d]) /\
   (!a b. --(vector[a;b]):real^2 = vector[--a;--b]) /\
   (!c a b. c % vector[a;b]:real^2 = vector[c * a;c * b])`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT;
              VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2]);;

let TR_TENSOR_WIRE_GEOMETRY_SECTOR = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (m:A metric) a b oo x z.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_local good (mspace m) (\u v. mdist m (u,v)) /\
        tr_shared_spectral_books_is_geodesic m /\
        tr_shared_spectral_books_is_segment m a oo x /\
        tr_shared_spectral_books_is_segment m b oo z /\
        (!t. t IN real_interval[&0,&1]
             ==> mdist m (a t,b t) = mdist m (x,z) * t)
        ==> tr_tensor_wire_geometry_sector_laws good
              (mdist m (oo,x)) (mdist m (oo,z)) (mdist m (x,z))
              (\t. mdist m (x,b t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_is_segment] THEN
  STRIP_TAC THEN
  STRIP_ASSUME_TAC ENDS_IN_UNIT_REAL_INTERVAL THEN
  MP_TAC(ISPECL [`m:A metric`; `a:real->A`; `b:real->A`; `mdist m (oo:A,x)`;
                 `mdist m (oo:A,z)`; `mdist m (x:A,z)`; `&1`]
    TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_TRIANGLE_SEMINORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_01;
    TR_TENSOR_WIRE_GEOMETRY_LOCAL_BUSEMANN]; ALL_TAC] THEN
  ABBREV_TAC `H = tr_shared_spectral_books_sector_map (m:A metric) a b` THEN
  DISCH_THEN(X_CHOOSE_THEN `nrm:real^2->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!r. r IN real_interval[&0,&1]
        ==> H(vector[r;&0]:real^2) = (a:real->A) r /\
            H(vector[&0;r]:real^2) = (b:real->A) r`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_AXES THEN
    ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1]
          ==> mdist m ((a:real->A) s,(b:real->A) t) =
              nrm(vector[s;&0] - vector[&0;t])`
  (LABEL_TAC "ab") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`vector[s;&0]:real^2`; `vector[&0;t]:real^2`]) THEN
    REWRITE_TAC[tr_shared_spectral_books_sector_domain; IN_ELIM_THM;
                VECTOR_2; REAL_ADD_RID; REAL_ADD_LID; REAL_LE_REFL] THEN
    ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `mdist m (oo:A,x) = nrm(vector[&1;&0]:real^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MDIST_SYM; TR_TENSOR_WIRE_GEOMETRY_VECTOR2_ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `mdist m (oo:A,z) = nrm(vector[&0;&1]:real^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_VECTOR2_ARITH;
                TR_TENSOR_WIRE_GEOMETRY_SEMINORM_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `mdist m (x:A,z) = nrm(vector[&1;&0] - vector[&0;&1]:real^2)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_SECTOR_N THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_PATCH THEN
    MAP_EVERY EXISTS_TAC
     [`m:A metric`; `H:real^2->A`;
      `tr_shared_spectral_books_sector_domain (real_interval[&0,&1])`] THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_DOMAIN_ICC_INTERIOR_NONEMPTY;
                 REAL_LT_01] THEN
    X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
    MP_TAC(ISPECL [`m:A metric`; `a:real->A`; `b:real->A`;
                   `real_interval[&0,&1]`; `mdist m (x:A,z)`; `p:real^2`]
      TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_BOUNDARY_DIST) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[IN_REAL_INTERVAL; TR_TENSOR_WIRE_GEOMETRY_VECTOR2_ARITH]]);;

let TR_TENSOR_WIRE_GEOMETRY_TIGHT_SCALING = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (m:A metric) s e c x y f t q.
        tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ c IN s /\ x IN s /\ y IN s /\
        tr_tensor_wire_geometry_tight good s c x y e /\
        e c x + e c y = e x y /\
        tr_tensor_wire_geometry_local good (mspace m) (\u v. mdist m (u,v)) /\
        tr_shared_spectral_books_sector_busemann m /\
        (!i. i IN s ==> f i IN mspace m) /\
        (!i j. i IN s /\ j IN s ==> mdist m (f i,f j) = e i j) /\
        &0 <= t /\ t <= &1 /\
        (!i. i IN s
             ==> tr_shared_spectral_books_sector_fraction m (f c) (f i) (q i) t)
        ==> !i j. i IN s /\ j IN s ==> mdist m (q i,q j) = t * e i j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_shared_spectral_books_sector_fraction]) THEN
  SUBGOAL_THEN
   `!a b. a IN s /\ b IN s ==> mdist m ((q:I->A) a,q b) <= t * e a b`
  (LABEL_TAC "le") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `tr_shared_spectral_books_sector_busemann (m:A metric)` THEN
    REWRITE_TAC[tr_shared_spectral_books_sector_busemann] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(f:I->A) c`; `(f:I->A) a`; `(f:I->A) c`; `(f:I->A) b`;
      `(q:I->A) a`; `(q:I->A) b`; `t:real`]) THEN
    ASM_SMT_TAC[tr_shared_spectral_books_sector_fraction; IN_REAL_INTERVAL;
      MDIST_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = &0` THENL
   [ASM_SMT_TAC[MDIST_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `t * (e:I->I->real) x y <= mdist m ((q:I->A) x,q y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A metric`; `(f:I->A) x`; `(q:I->A) x`; `(f:I->A) y`]
      MDIST_TRIANGLE) THEN
    MP_TAC(ISPECL [`m:A metric`; `(q:I->A) x`; `(q:I->A) y`; `(f:I->A) y`]
      MDIST_TRIANGLE) THEN
    ASM_SMT_TAC[MDIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. (inv t * a <= b <=> a <= t * b) /\ (b <= inv t * a <=> t * b <= a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_wire_geometry_tight good s c x y (e:I->I->real)` THEN
  REWRITE_TAC[tr_tensor_wire_geometry_tight] THEN
  DISCH_THEN(MP_TAC o SPEC `\a b. inv t * mdist m ((q:I->A) a,q b)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o
        GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`s:I->bool`;
        `tr_tensor_wire_geometry_distance_pull (\u v. mdist m (u,v)) (q:I->A)`;
        `inv t`]) THEN
      REWRITE_TAC[tr_tensor_wire_geometry_distance_pull] THEN
      ASM_SMT_TAC[tr_tensor_wire_geometry_local;
                  tr_tensor_wire_geometry_distance_pull; MDIST_0];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[MDIST_0];
      ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM]];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_COMPARISONS = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d x y c t z.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d /\
        x IN s /\ y IN s /\ c IN s /\ z IN s /\ &0 <= t /\ t <= &1 /\
        tr_tensor_wire_geometry_between d x y c t
        ==> d c z pow 2 <= (&1 - t) * d x z pow 2 + t * d y z pow 2 -
                           t * (&1 - t) * d x y pow 2 /\
            (~tr_tensor_wire_geometry_has_plane good
             ==> d c x + d c z <= d x z \/ d c y + d c z <= d y z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
  DISCH_THEN(LABEL_TAC "laws" o last o CONJUNCTS) THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo s (d:I->I->real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_wire_laws]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_TIGHTEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:I->I->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo s (e:I->I->real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_wire_laws]; ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_wire_geometry_between (d:I->I->real) x y c t` THEN
  REWRITE_TAC[tr_tensor_wire_geometry_between] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:I->I->real) c x = t * d x y` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_is_pseudo]; ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`; `s:I->bool`;
                 `e:I->I->real`] TR_TENSOR_WIRE_GEOMETRY_FAMILY_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:wire_term metric`
   (X_CHOOSE_THEN `f:I->wire_term` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr_shared_spectral_books_sector_busemann (m:wire_term metric)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOCAL_BUSEMANN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> tr_tensor_wire_geometry_sector_laws
              (good:(I->bool)->(I->I->real)->bool)
              ((d:I->I->real) c i) (d c z) ((e:I->I->real) i z)
              (\u. mdist m ((f:I->wire_term) i,
                            tr_shared_spectral_books_sector_segment m
                              (f c) (f z) u))`
  (LABEL_TAC "sl") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(d:I->I->real) c i =
      mdist m ((f:I->wire_term) c,f i) /\
      d c z = mdist m (f c,f z) /\
      (e:I->I->real) i z = mdist m (f i,f z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_SECTOR THEN
    EXISTS_TAC
     `tr_shared_spectral_books_sector_segment
        (m:wire_term metric)
        ((f:I->wire_term) c) (f i)` THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT; ETA_AX] THEN
    X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`good:(I->bool)->(I->I->real)->bool`; `m:wire_term metric`; `s:I->bool`;
      `e:I->I->real`; `c:I`; `x:I`; `y:I`; `f:I->wire_term`; `u:real`;
      `\j:I. tr_shared_spectral_books_sector_segment
               (m:wire_term metric)
               ((f:I->wire_term) c) (f j) u`]
     TR_TENSOR_WIRE_GEOMETRY_TIGHT_SCALING) THEN
    ASM_SMT_TAC[IN_REAL_INTERVAL;
                TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION];
    ALL_TAC] THEN
  USE_THEN "sl" (fun th ->
    MP_TAC(MP (SPEC `x:I` th) (ASSUME `(x:I) IN s`)) THEN
    MP_TAC(MP (SPEC `y:I` th) (ASSUME `(y:I) IN s`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`good:(I->bool)->(I->I->real)->bool`; `t:real`; `(d:I->I->real) x y`;
    `(d:I->I->real) c z`; `(e:I->I->real) x z`; `(e:I->I->real) y z`;
    `\u. mdist m ((f:I->wire_term) x,
                  tr_shared_spectral_books_sector_segment m (f c) (f z) u)`;
    `\u. mdist m ((f:I->wire_term) y,
                  tr_shared_spectral_books_sector_segment m (f c) (f z) u)`]
   TR_TENSOR_WIRE_GEOMETRY_GLUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG]; ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_shared_spectral_books_sector_segment
        (m:wire_term metric)
        ((f:I->wire_term) c) (f z) u IN mspace m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:wire_term metric`; `(f:I->wire_term) c`;
                     `(f:I->wire_term) z`]
        TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT) THEN
      ASM_SIMP_TAC[tr_shared_spectral_books_is_segment; IN_REAL_INTERVAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[MDIST_TRIANGLE; MDIST_SYM];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&1 - t) * (e:I->I->real) x z pow 2 + t * e y z pow
      2 - t * (&1 - t) * d x y pow 2` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= a' /\ b <= b' ==> a + b - c <= a' + b' - c`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2;
      TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Results.                                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_FAMILY_CAT = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d x y c t z.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d /\
        x IN s /\ y IN s /\ c IN s /\ z IN s /\ &0 <= t /\ t <= &1 /\
        tr_tensor_wire_geometry_between d x y c t
        ==> d c z pow 2 <= (&1 - t) * d x z pow 2 + t * d y z pow 2 -
                           t * (&1 - t) * d x y pow 2`,
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_COMPARISONS]);;

let TR_TENSOR_WIRE_GEOMETRY_FAMILY_PLANE = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d t (p:I->real^2).
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d /\
        tr_tensor_wire_geometry_non_tree s d /\
        FINITE t /\ ~(t = {})
        ==> good t (\x y. dist(p x,p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_wire_geometry_has_plane (good:(I->bool)->(I->I->real)->bool)`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[tr_tensor_wire_geometry_has_plane;
      tr_tensor_wire_geometry_local; tr_tensor_wire_geometry_distance_pull]]
        THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "laws" (last(CONJUNCTS th)) THEN
    LABEL_TAC "ins" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo s (d:I->I->real)`
  MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_wire_laws]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_is_pseudo] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "dcomm") (LABEL_TAC "dtri"))) THEN
  UNDISCH_TAC `tr_tensor_wire_geometry_non_tree s (d:I->I->real)` THEN
  REWRITE_TAC[tr_tensor_wire_geometry_non_tree; REAL_MAX_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:I` (X_CHOOSE_THEN `y:I`
    (X_CHOOSE_THEN `z:I` (X_CHOOSE_THEN `w:I` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < (d:I->I->real) x y` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = ((d:I->I->real) x z - d y z + d x y) / &2` THEN
  ABBREV_TAC `r = a / (d:I->I->real) x y` THEN
  SUBGOAL_THEN `&0 <= r /\ r <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?z0:I. ~(z0 IN s)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `~((:I) SUBSET s) ==> ?x:I. ~(x IN s)`) THEN
    ASM_SMT_TAC[INFINITE; FINITE_SUBSET];
    ALL_TAC] THEN
  USE_THEN "ins" (MP_TAC o SPECL
    [`s:I->bool`; `d:I->I->real`; `x:I`; `y:I`; `r:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:I`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:I->I->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:I->I->real) x y = d x y /\ e x z = d x z /\ e y z = d y z /\
                e x w = d x w /\ e y w = d y w /\ e z w = d z w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_is_pseudo (z0 INSERT s) (e:I->I->real)`
  MP_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_wire_laws; FINITE_INSERT;
                NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_is_pseudo; IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (LABEL_TAC "tri"))) THEN
  UNDISCH_TAC `tr_tensor_wire_geometry_between (e:I->I->real) x y z0 r` THEN
  REWRITE_TAC[tr_tensor_wire_geometry_between] THEN STRIP_TAC THEN
  USE_THEN "comm" (MP_TAC o SPECL [`z0:I`; `x:I`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "comm" (MP_TAC o SPECL [`z:I`; `z0:I`]) THEN
  USE_THEN "tri" (MP_TAC o SPECL [`z:I`; `z0:I`; `w:I`]) THEN
  SUBGOAL_THEN `r * (d:I->I->real) x y = a` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`; `z0 INSERT s:I->bool`;
                 `e:I->I->real`; `x:I`; `y:I`; `z0:I`; `r:real`; `z:I`]
    TR_TENSOR_WIRE_GEOMETRY_COMPARISONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT;
                    tr_tensor_wire_geometry_between];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`good:(I->bool)->(I->I->real)->bool`; `z0 INSERT s:I->bool`;
                 `e:I->I->real`; `x:I`; `y:I`; `z0:I`; `r:real`; `w:I`]
    TR_TENSOR_WIRE_GEOMETRY_COMPARISONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY; IN_INSERT;
                    tr_tensor_wire_geometry_between];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;
