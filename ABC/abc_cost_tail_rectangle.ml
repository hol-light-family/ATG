(* ========================================================================= *)
(* The rectangle estimate from two ranks (the variant of section 10 needed   *)
(* in section 12.1 of the abc paper): ABC_COST_UPPER_PRICE_CHEAP_RECTANGLE.  *)
(* The packet legs sit at the bottom corners of the unit-width rectangle     *)
(* L0, L, M, M0 and the transport legs at the top corners; this placement    *)
(* is the midpoint of a horizontal and a vertical two-point placement,       *)
(* priced by the two flattening ranks with the constant overhead of the      *)
(* midpoint rule; the packet legs are then moved out to A and T.             *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_upper_defs.ml,                      *)
(* ABC/abc_cost_scene.ml and ABC/abc_cost_tail_cuts.ml).                     *)
(* - The upper price is cheap with abc_cost_upper_price k cheap (k:A ring);  *)
(*   the scene is sc:abc_cost_scene (validity in the type), with the height  *)
(*   abc_cost_scene_height sc and the long gap abc_cost_scene_g sc.          *)
(* - The index sets are FINITE formats XA, XL, XM, XT; Z:idx->A is a tensor  *)
(*   on the codes ixpair a (ixpair l (ixpair m t)); the number of the        *)
(*   indices is the CARD of the product format.                              *)
(* - The two rank bounds are tr_matrix_approx_low_rank k (XM CROSS XT)       *)
(*   (XA CROSS XL) (exp h) (abc_cost_hcut Z) and likewise for abc_cost_vcut  *)
(*   with rows XL CROSS XM and columns XA CROSS XT (the HOL pair indices of  *)
(*   abc_cost_hcut, abc_cost_vcut); see ABC/abc_cost_upper_matrix.ml. They   *)
(*   imply that Z lies in ring_carrier k on the format.                      *)
(* - The logarithms of the numbers of elements of XA and XT (the formats     *)
(*   may be empty) are lib_rlog(&(CARD XA)) and lib_rlog(&(CARD XT)).        *)
(* - The internal lemmas: ABC_COST_TAIL_RECTANGLE_HORIZONTAL, _VERTICAL (the *)
(*   two collapses), _MID (the midpoint step; the sites are in real^2, the   *)
(*   site type of abc_cost_upper_price_has_mid), _MOVE (the move of the      *)
(*   packet legs), with the helpers _LOW_RANK_CARRIER, _LOW_RANK_IDX (the    *)
(*   rank bounds of abc_cost_hcut, abc_cost_vcut transferred to formats of   *)
(*   idx codes), _QUAD (format and support of a quad of atoms),              *)
(*   _HCUT_CARRIER and _MOVE_TERM.                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_defs.ml";;
needs "ABC/abc_cost_scene.ml";;
needs "ABC/abc_cost_tail_cuts.ml";;
needs "ABC/abc_cost_upper_matrix.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: rank transfers, the two collapses, the quad layout, the  *)
(* move of the packet legs and the midpoint step.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_TAIL_RECTANGLE_LOW_RANK_IDX = prove
 (`!(r:A ring) (X1:idx->bool) (X2:idx->bool) (Y1:idx->bool) (Y2:idx->bool)
    rk (a:idx#idx->idx#idx->A).
        tr_matrix_approx_low_rank r (X1 CROSS X2) (Y1 CROSS Y2) rk a
        ==> tr_matrix_approx_low_rank r (ixprod X1 X2) (ixprod Y1 Y2) rk
              (\p q. a (ixfst p,ixsnd p) (ixfst q,ixsnd q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`ixprod X1 X2`; `ixprod Y1 Y2`; `\p:idx. (ixfst p,ixsnd p)`;
    `\q:idx. (ixfst q,ixsnd q)`] o
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX)) THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; IN_CROSS] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ABC_COST_STACK_RANK_EQ_LEMMA) THEN
  SIMP_TAC[RMATRIX_REINDEX_COMPONENT]);;

let ABC_COST_TAIL_RECTANGLE_PULL = prove
 (`!(k:A ring) cheap (pa:real^2) (pb:real^2) (X1:idx->bool) (X2:idx->bool)
    (Y1:idx->bool) (Y2:idx->bool) (a:idx#idx->idx#idx->A) (h:real) L
    (Z:idx->A) f.
        tr_matrix_approx_low_rank k (X1 CROSS X2) (Y1 CROSS Y2) (exp h) a
        ==> abc_cost_upper_price k cheap /\
            FINITE X1 /\ FINITE X2 /\ FINITE Y1 /\ FINITE Y2 /\
            tr_tensor_layout_local L
              (tr_tensor_layout_prod
                 (tr_tensor_layout_atom pb (ixprod X1 X2))
                 (tr_tensor_layout_atom pa (ixprod Y1 Y2))) f /\
            (!q. q IN tr_tensor_layout_fmt L
                 ==> Z q = a (ixfst(ixfst(f q)),ixsnd(ixfst(f q)))
                             (ixfst(ixsnd(f q)),ixsnd(ixsnd(f q))))
            ==> cheap L Z (dist(pb,pa) * h)`,
  ASM_SMT_TAC[ABC_COST_TAIL_RECTANGLE_LOW_RANK_IDX;
    ABC_COST_UPPER_PRICE_MATRIX_OF_RANK_LE; TR_BASIC_FINITE_IXPROD;
    ABC_COST_UPPER_PRICE_CHEAP_OF_PULL; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_MATRIX_APPROX_BASIC_LOW_RANK_CARRIER;
    TR_BASIC_IXPROD_FST_SND; IN_CROSS]);;

let ABC_COST_TAIL_RECTANGLE_HORIZONTAL = prove
 (`!(k:A ring) cheap (pa:real^2) (pb:real^2) (XA:idx->bool) (XL:idx->bool)
    (XM:idx->bool) (XT:idx->bool) (Z:idx->A) (h:real).
        abc_cost_upper_price k cheap /\
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT /\
        tr_matrix_approx_low_rank k (XM CROSS XT) (XA CROSS XL) (exp h)
          (abc_cost_hcut Z)
        ==> cheap (tr_tensor_layout_prod (tr_tensor_layout_atom pa XA)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom pa XL)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom pb XM)
                          (tr_tensor_layout_atom pb XT))))
                  Z (dist(pb,pa) * h)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP ABC_COST_TAIL_RECTANGLE_PULL) THEN
  EXISTS_TAC
   `\q:idx. ixpair (ixpair (ixfst(ixsnd(ixsnd q))) (ixsnd(ixsnd(ixsnd q))))
                   (ixpair (ixfst q) (ixfst(ixsnd q)))` THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; abc_cost_hcut]);;

let ABC_COST_TAIL_RECTANGLE_VERTICAL = prove
 (`!(k:A ring) cheap (pa:real^2) (pb:real^2) (XA:idx->bool) (XL:idx->bool)
    (XM:idx->bool) (XT:idx->bool) (Z:idx->A) (v:real).
        abc_cost_upper_price k cheap /\
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT /\
        tr_matrix_approx_low_rank k (XL CROSS XM) (XA CROSS XT) (exp v)
          (abc_cost_vcut Z)
        ==> cheap (tr_tensor_layout_prod (tr_tensor_layout_atom pa XA)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom pb XL)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom pb XM)
                          (tr_tensor_layout_atom pa XT))))
                  Z (dist(pb,pa) * v)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP ABC_COST_TAIL_RECTANGLE_PULL) THEN
  EXISTS_TAC
   `\q:idx. ixpair (ixpair (ixfst(ixsnd q)) (ixfst(ixsnd(ixsnd q))))
                   (ixpair (ixfst q) (ixsnd(ixsnd(ixsnd q))))` THEN
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; abc_cost_vcut]);;

let ABC_COST_TAIL_RECTANGLE_QUAD = prove
 (`!(a:real^2) (b:real^2) (c:real^2) (d:real^2) (XA:idx->bool) (XL:idx->bool)
    (XM:idx->bool) (XT:idx->bool).
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT
        ==> tr_tensor_layout_fmt
              (tr_tensor_layout_prod (tr_tensor_layout_atom a XA)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom b XL)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom c XM)
                       (tr_tensor_layout_atom d XT)))) =
            ixprod XA (ixprod XL (ixprod XM XT)) /\
            tr_tensor_layout_supp
              (tr_tensor_layout_prod (tr_tensor_layout_atom a XA)
                 (tr_tensor_layout_prod (tr_tensor_layout_atom b XL)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom c XM)
                       (tr_tensor_layout_atom d XT)))) SUBSET {a,b,c,d}`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let ABC_COST_TAIL_RECTANGLE_HCUT_CARRIER = prove
 (`!(k:A ring) (XA:idx->bool) (XL:idx->bool) (XM:idx->bool) (XT:idx->bool)
    rk (Z:idx->A).
        tr_matrix_approx_low_rank k (XM CROSS XT) (XA CROSS XL) rk
          (abc_cost_hcut Z)
        ==> !q. q IN ixprod XA (ixprod XL (ixprod XM XT))
                ==> Z q IN ring_carrier k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(XM:idx->bool) CROSS (XT:idx->bool)`;
                 `(XA:idx->bool) CROSS (XL:idx->bool)`; `rk:real`;
                 `abc_cost_hcut (Z:idx->A)`]
    TR_MATRIX_APPROX_BASIC_LOW_RANK_CARRIER) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; abc_cost_hcut] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ABC_COST_TAIL_RECTANGLE_MOVE_TERM = prove
 (`!(k:A ring) (Z:idx->A) (XA:idx->bool) (XT:idx->bool) x x0 y0 y i0 j0.
        (!x y. x IN XA /\ y IN XT
               ==> Z (ixpair x (ixpair x0 (ixpair y0 y))) IN ring_carrier k) /\
        x IN XA /\ y IN XT /\ i0 IN XA /\ j0 IN XT
        ==> ring_mul k
              (ring_mul k (Z (ixpair x (ixpair x0 (ixpair y0 y))))
                 (ring_mul k (if x = i0 then ring_1 k else ring_0 k)
                             (if y = j0 then ring_1 k else ring_0 k)))
              (ring_1 k) =
            (if y = j0
             then (if x = i0 then Z (ixpair i0 (ixpair x0 (ixpair y0 j0)))
                   else ring_0 k)
             else ring_0 k)`,
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_0;
    RING_1]);;

let ABC_COST_TAIL_RECTANGLE_MOVE = prove
 (`!(k:A ring) cheap (sa:real^2) (sl:real^2) (sm:real^2) (st:real^2)
    (sa':real^2) (st':real^2) (XA:idx->bool) (XL:idx->bool) (XM:idx->bool)
    (XT:idx->bool) (Z:idx->A) (b:real).
        abc_cost_upper_price k cheap /\
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT /\
        (!q. q IN ixprod XA (ixprod XL (ixprod XM XT))
             ==> Z q IN ring_carrier k) /\
        cheap (tr_tensor_layout_prod (tr_tensor_layout_atom sa XA)
                (tr_tensor_layout_prod (tr_tensor_layout_atom sl XL)
                   (tr_tensor_layout_prod (tr_tensor_layout_atom sm XM)
                      (tr_tensor_layout_atom st XT)))) Z b
        ==> cheap (tr_tensor_layout_prod (tr_tensor_layout_atom sa' XA)
                    (tr_tensor_layout_prod (tr_tensor_layout_atom sl XL)
                       (tr_tensor_layout_prod (tr_tensor_layout_atom sm XM)
                          (tr_tensor_layout_atom st' XT)))) Z
                  (b + (dist(sa,sa') * lib_rlog(&(CARD XA)) +
                        dist(st,st') * lib_rlog(&(CARD XT))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. tr_tensor_wire (k:A ring) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; RING_0; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_UPPER_PRICE_CHEAP_OF_PULL_CONTRACT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`;
    `tr_tensor_layout_prod
       (tr_tensor_layout_prod (tr_tensor_layout_atom (sa:real^2) XA)
          (tr_tensor_layout_prod (tr_tensor_layout_atom sl XL)
             (tr_tensor_layout_prod (tr_tensor_layout_atom sm XM)
                (tr_tensor_layout_atom st XT))))
       (tr_tensor_layout_prod (tr_tensor_layout_wire sa sa' XA)
                              (tr_tensor_layout_wire st st' XT))`;
    `tr_tensor_layout_prod (tr_tensor_layout_atom (sa:real^2) XA)
                           (tr_tensor_layout_atom st XT)`;
    `tr_tensor_tmul (k:A ring) Z
       (tr_tensor_tmul k (tr_tensor_wire k) (tr_tensor_wire k))`;
    `\pz:idx. ixpair
       (ixpair (ixfst(ixsnd pz))
          (ixpair (ixfst(ixsnd(ixfst pz)))
             (ixpair (ixfst(ixsnd(ixsnd(ixfst pz)))) (ixsnd(ixsnd pz)))))
       (ixpair (ixpair (ixfst(ixsnd pz)) (ixfst(ixfst pz)))
          (ixpair (ixsnd(ixsnd pz)) (ixsnd(ixsnd(ixsnd(ixfst pz))))))`;
    `\pz:idx. ring_1 (k:A ring)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; ABC_COST_TAIL_RECTANGLE_QUAD;
                 TR_TENSOR_LAYOUT_REL_WIRE; TR_TENSOR_TMUL_APPLY] THEN
    ASM_SMT_TAC[RING_MUL; TR_BASIC_IXPROD_FST_SND];
    ASM_SIMP_TAC[ABC_COST_UPPER_PRICE_TMUL_PRIME; ABC_COST_UPPER_PRICE_WIRE;
                 ABC_COST_TAIL_RECTANGLE_QUAD; TR_TENSOR_TMUL_APPLY; RING_MUL];
    ASM_SIMP_TAC[tr_tensor_layout_local; tr_tensor_layout_wire;
                 TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
                 TR_BASIC_IXPAIR;
                 TR_BASIC_IXPAIR_IN_IXPROD];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD;
               TR_TENSOR_LAYOUT_REL_ATOM] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY; TR_TENSOR_WIRE_APPLY] THEN
  X_GEN_TAC `i0:idx` THEN DISCH_TAC THEN X_GEN_TAC `x0:idx` THEN DISCH_TAC THEN
  X_GEN_TAC `y0:idx` THEN DISCH_TAC THEN X_GEN_TAC `j0:idx` THEN DISCH_TAC THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    (ISPECL [`k:A ring`; `XA:idx->bool`; `XT:idx->bool`]
       TR_TENSOR_LAYOUT_RING_SUM_IXPROD) (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPAIR; RING_MUL; RING_1; RING_0; TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) XA
      (\x. ring_sum k XT
         (\y. if y = j0
              then (if x = i0 then (Z:idx->A) (ixpair i0 (ixpair x0 (ixpair y0 j0)))
                    else ring_0 k)
              else ring_0 k))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SMT_TAC[ABC_COST_TAIL_RECTANGLE_MOVE_TERM; TR_BASIC_IXPAIR_IN_IXPROD]] THEN
  SUBGOAL_THEN
   `!x:idx. (if x = i0 then (Z:idx->A) (ixpair i0 (ixpair x0 (ixpair y0 j0)))
             else ring_0 k) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; TR_BASIC_IXPAIR_IN_IXPROD];
      ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; TR_BASIC_IXPAIR_IN_IXPROD]);;

let ABC_COST_TAIL_RECTANGLE_MID = prove
 (`!(k:A ring) cheap (t:real) (w:real) (n:num) (XA:idx->bool) (XL:idx->bool)
    (XM:idx->bool) (XT:idx->bool) (Z:idx->A) (h:real) (v:real).
        abc_cost_upper_price k cheap /\ &0 <= t /\
        abc_cost_upper_price_has_mid k cheap w n /\ &2 <= w /\
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT /\
        CARD (ixprod XA (ixprod XL (ixprod XM XT))) <= n /\
        tr_matrix_approx_low_rank k (XM CROSS XT) (XA CROSS XL) (exp h)
          (abc_cost_hcut Z) /\
        tr_matrix_approx_low_rank k (XL CROSS XM) (XA CROSS XT) (exp v)
          (abc_cost_vcut Z)
        ==> cheap
              (tr_tensor_layout_prod
                 (tr_tensor_layout_atom (abc_cost_scene_pt (&0) (&0)) XA)
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_atom (abc_cost_scene_pt (&0) t) XL)
                    (tr_tensor_layout_prod
                       (tr_tensor_layout_atom (abc_cost_scene_pt (&1) t) XM)
                       (tr_tensor_layout_atom (abc_cost_scene_pt (&1) (&0))
                          XT))))
              Z (h + t * v + log(&2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `L = tr_tensor_layout_prod
          (tr_tensor_layout_atom (abc_cost_scene_pt (&0) (&0)) XA)
          (tr_tensor_layout_prod
             (tr_tensor_layout_atom (abc_cost_scene_pt (&0) t) XL)
             (tr_tensor_layout_prod
                (tr_tensor_layout_atom (abc_cost_scene_pt (&1) t) XM)
                (tr_tensor_layout_atom (abc_cost_scene_pt (&1) (&0)) XT)))` THEN
  SUBGOAL_THEN
   `tr_tensor_layout_map (L:(real^2)layout)
      (\z:real^2. abc_cost_scene_pt (&2 * z$1) (&0)) =
    tr_tensor_layout_prod
      (tr_tensor_layout_atom (abc_cost_scene_pt (&0) (&0)) XA)
      (tr_tensor_layout_prod
         (tr_tensor_layout_atom (abc_cost_scene_pt (&0) (&0)) XL)
         (tr_tensor_layout_prod
            (tr_tensor_layout_atom (abc_cost_scene_pt (&2) (&0)) XM)
            (tr_tensor_layout_atom (abc_cost_scene_pt (&2) (&0)) XT)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM;
      abc_cost_scene_pt; VECTOR_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cheap:(real^2)layout->(idx->A)->real->bool)
      (tr_tensor_layout_map (L:(real^2)layout)
         (\z:real^2. abc_cost_scene_pt (&2 * z$1) (&0)))
      (Z:idx->A) (&2 * h)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                   `abc_cost_scene_pt (&0) (&0)`; `abc_cost_scene_pt (&2) (&0)`;
                   `XA:idx->bool`; `XL:idx->bool`; `XM:idx->bool`;
                   `XT:idx->bool`; `Z:idx->A`; `h:real`]
      ABC_COST_TAIL_RECTANGLE_HORIZONTAL) THEN
    ASM_REWRITE_TAC[ABC_COST_SCENE_DIST_PT] THEN
    ASM_SMT_TAC[POW_2_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cheap:(real^2)layout->(idx->A)->real->bool)
      (tr_tensor_layout_map (L:(real^2)layout)
         (\z:real^2. abc_cost_scene_pt (&0) (&2 * z$2)))
      (Z:idx->A) (&2 * t * v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_MAP_ATOM;
      abc_cost_scene_pt; VECTOR_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[GSYM abc_cost_scene_pt] THEN
    MP_TAC(ISPECL [`k:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                   `abc_cost_scene_pt (&0) (&0)`;
                   `abc_cost_scene_pt (&0) (&2 * t)`;
                   `XA:idx->bool`; `XL:idx->bool`; `XM:idx->bool`;
                   `XT:idx->bool`; `Z:idx->A`; `v:real`]
      ABC_COST_TAIL_RECTANGLE_VERTICAL) THEN
    ASM_REWRITE_TAC[ABC_COST_SCENE_DIST_PT; REAL_SUB_RZERO; REAL_POW_ZERO; ARITH_EQ;
      REAL_ADD_LID] THEN
    SUBGOAL_THEN `sqrt ((&0 - &2 * t) pow 2) = &2 * t` SUBST1_TAC THENL
     [REWRITE_TAC[POW_2_SQRT_ABS] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^2. inv(&2) % abc_cost_scene_pt (&0) (&2 * x$2) +
                inv(&2) % abc_cost_scene_pt (&2 * x$1) (&0)) = (\x. x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; abc_cost_scene_pt;
                VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`L:(real^2)layout`; `\z:real^2. abc_cost_scene_pt (&0) (&2 * z$2)`;
    `\z:real^2. abc_cost_scene_pt (&2 * z$1) (&0)`; `Z:idx->A`;
    `&2 * t * v`; `&2 * h`;
    `{abc_cost_scene_pt (&2) (&0), abc_cost_scene_pt (&0) (&0)}`] o
    REWRITE_RULE[abc_cost_upper_price_has_mid]) THEN
  SUBGOAL_THEN
   `tr_tensor_flat_width
      {abc_cost_scene_pt (&2) (&0), abc_cost_scene_pt (&0) (&0)} = &2`
  SUBST1_TAC THENL
   [REWRITE_TAC[TR_TENSOR_FLAT_CAP_WIDTH_PAIR; ABC_COST_SCENE_DIST_PT] THEN
    ASM_SMT_TAC[POW_2_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (L:(real^2)layout) =
    ixprod XA (ixprod XL (ixprod XM XT))`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_SIMP_TAC[ABC_COST_TAIL_RECTANGLE_QUAD]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NOT_INSERT_EMPTY] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_COST_TAIL_RECTANGLE_HCUT_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`abc_cost_scene_pt (&0) (&0)`; `abc_cost_scene_pt (&0) (&0)`;
                   `abc_cost_scene_pt (&2) (&0)`; `abc_cost_scene_pt (&2) (&0)`;
                   `XA:idx->bool`; `XL:idx->bool`; `XM:idx->bool`;
                   `XT:idx->bool`] ABC_COST_TAIL_RECTANGLE_QUAD) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_ID]);;

(* ------------------------------------------------------------------------- *)
(* The rectangle estimate.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_UPPER_PRICE_CHEAP_RECTANGLE = prove
 (`!(k:A ring) cheap (sc:abc_cost_scene) (w:real) (n:num)
    (XA:idx->bool) (XL:idx->bool) (XM:idx->bool) (XT:idx->bool)
    (Z:idx->A) (h:real) (v:real).
        abc_cost_upper_price k cheap /\ &0 <= abc_cost_scene_height sc /\
        abc_cost_upper_price_has_mid k cheap w n /\ &2 <= w /\
        FINITE XA /\ FINITE XL /\ FINITE XM /\ FINITE XT /\
        CARD (ixprod XA (ixprod XL (ixprod XM XT))) <= n /\
        tr_matrix_approx_low_rank k (XM CROSS XT) (XA CROSS XL) (exp h)
          (abc_cost_hcut Z) /\
        tr_matrix_approx_low_rank k (XL CROSS XM) (XA CROSS XT) (exp v)
          (abc_cost_vcut Z)
        ==> cheap
              (tr_tensor_layout_prod
                 (tr_tensor_layout_atom (abc_cost_scene_a sc) XA)
                 (tr_tensor_layout_prod
                    (tr_tensor_layout_atom (abc_cost_scene_l sc) XL)
                    (tr_tensor_layout_prod
                       (tr_tensor_layout_atom (abc_cost_scene_m sc) XM)
                       (tr_tensor_layout_atom (abc_cost_scene_t sc) XT))))
              Z
              (h + abc_cost_scene_height sc * v + log(&2) +
               (lib_rlog(&(CARD XA)) +
                abc_cost_scene_g sc * lib_rlog(&(CARD XT))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                 `abc_cost_scene_pt (&0) (&0)`;
                 `abc_cost_scene_l sc`; `abc_cost_scene_m sc`;
                 `abc_cost_scene_pt (&1) (&0)`;
                 `abc_cost_scene_a sc`; `abc_cost_scene_t sc`;
                 `XA:idx->bool`; `XL:idx->bool`; `XM:idx->bool`;
                 `XT:idx->bool`; `Z:idx->A`;
                 `h + abc_cost_scene_height sc * v + log(&2)`]
    ABC_COST_TAIL_RECTANGLE_MOVE) THEN
  ASM_SMT_TAC[ABC_COST_TAIL_RECTANGLE_HCUT_CARRIER; abc_cost_scene_l;
    abc_cost_scene_m; ABC_COST_TAIL_RECTANGLE_MID; ABC_COST_SCENE_DIST_AL0;
    ABC_COST_SCENE_DIST_M0T; abc_cost_scene_l0; abc_cost_scene_m0; DIST_SYM]);;
