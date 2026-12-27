(* ========================================================================= *)
(* Every challenge is won (TR_SCHANUEL_CUBE_AMPLIFICATION_WINS): a           *)
(* coefficient and a coarse batch ready for the challenge (_PREP);           *)
(* microscopic prices on regularized stencils with small mean error          *)
(* (_FRAME); geodesic hulls of scaffold prices (_HULL); the tile lower       *)
(* bound under moderate scaffold excess (_TILE_BOUND); the lower and upper   *)
(* behaviour of the cube devices (_LOWER, _UPPER), which are good (_GOOD).   *)
(* With it the cube amplification TR_SCHANUEL_CUBE_OF_ESTIMATES is proved    *)
(* in Tensor/rh_price_tensor_height.ml.                                      *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_cube_basic.ml,                               *)
(* Tensor/tr_schanuel_cube_plane.ml, Tensor/tr_schanuel_cube_scaffold.ml).   *)
(* - None of the price laws is a hypothesis of                               *)
(*   TR_SCHANUEL_CUBE_OF_ESTIMATES. The wire laws                            *)
(*   (TR_SCHANUEL_TENSOR_PRICE_WIRELAWS, cited by                            *)
(*   TR_SCHANUEL_CUBE_PLANE_GEOMETRY) are used at the site types where the   *)
(*   proof uses the geometry laws tr_schanuel_cube_geodesic_geometry         *)
(*   (Tensor/tr_schanuel_cube_geodesic.ml). These types are: the plane       *)
(*   real^2 and real^2+real^2 (base prices, homogeneity, conic profile), num *)
(*   and the formal terms of the scaffold sites                              *)
(*   W = ((real^2->num)+(real^2 option))+(real^2->num) and of idx (geodesic  *)
(*   hulls, TR_SCHANUEL_CUBE_GEODESIC_REALIZE, for the lower bound on the    *)
(*   scaffold sites and the upper bound on target sites idx), the metric     *)
(*   spaces of the hulls (the sets of these terms) and their sums with       *)
(*   real^2 and W (chords, TR_SCHANUEL_CUBE_GEODESIC_CHORD), for the         *)
(*   coefficients A and for C. The other price laws that the proofs use      *)
(*   are theorems as well (in this file                                      *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE and                                 *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE of                              *)
(*   Tensor/tr_schanuel_tensor_price_labels.ml).                             *)
(* - The plane law (the existence of a planar price, for the base price) is  *)
(*   no hypothesis either: TR_SCHANUEL_CUBE_BASE cites its theorem           *)
(*   TR_SCHANUEL_TENSOR_PRICE_PRICE_PLANE of                                 *)
(*   Tensor/rh_price_tensor_height.ml. So TR_SCHANUEL_CUBE_OF_ESTIMATES,     *)
(*   which cites TR_SCHANUEL_CUBE_BASE, stands in that file too; this file   *)
(*   has the steps of its proof.                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_cube_basic.ml";;
needs "Tensor/tr_schanuel_cube_scaffold.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_PULL = prove
 (`!(k:A ring) (p1:(T)layout#(idx->A)->real) p2 (s:T->bool) (f:S->T) x.
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET s ==> p1 y = p2 y) /\
        x IN tr_schanuel_tensor_price_obj k /\
        IMAGE f (tr_schanuel_tensor_price_obj_supp k x) SUBSET s
        ==> tr_schanuel_tensor_price_price_pull k p1 f x =
            tr_schanuel_tensor_price_price_pull k p2 f x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_D = prove
 (`!(k:A ring) (p1:(T)layout#(idx->A)->real) p2 (s:T->bool) i j.
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET s ==> p1 y = p2 y) /\
        i IN s /\ j IN s
        ==> tr_schanuel_tensor_price_price_d k p1 i j =
            tr_schanuel_tensor_price_price_d k p2 i j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_price_d] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_RAW;
    TR_SCHANUEL_CUBE_SCAFFOLD_EDGE_SUPP]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_WIDTH = prove
 (`!(k:A ring) (p1:(T)layout#(idx->A)->real) p2 (s:T->bool) (J:S->bool) g.
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET s ==> p1 y = p2 y) /\
        FINITE J /\ IMAGE g J SUBSET s
        ==> tr_schanuel_tensor_price_price_width k p1 J g =
            tr_schanuel_tensor_price_price_width k p2 J g`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_price_width; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; TR_SCHANUEL_CUBE_SCAFFOLD_LABEL_SUPP]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_BASELINE_LOCAL = prove
 (`!(k:A ring) (iota:I->bool) r (p1:((I->num)+(I option))layout#(idx->A)->real) p2.
        FINITE iota /\
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET
             tr_schanuel_cube_boundary iota r ==> p1 y = p2 y)
        ==> tr_schanuel_cube_baseline k iota r p1 =
            tr_schanuel_cube_baseline k iota r p2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_cube_baseline] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `c:I->num` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_WIDTH THEN
  EXISTS_TAC `tr_schanuel_cube_boundary (iota:I->bool) r` THEN
  ASM_SIMP_TAC[tr_schanuel_cube_corner; TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX; SUBSET;
    FORALL_IN_IMAGE; tr_schanuel_cube_pins; TR_SCHANUEL_CUBE_ANCHOR]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_NEAR_LOCAL = prove
 (`!(k:A ring) (iota:I->bool) H v Ls eta_r r
    (p1:((I->num)+(I option))layout#(idx->A)->real) p2.
        FINITE iota /\
        (!W. W IN Ls
             ==> W IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_supp k W SUBSET iota) /\
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET
             tr_schanuel_cube_boundary iota r ==> p1 y = p2 y) /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p1
        ==> tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_cube_challenge_near] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_D];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_AMPLIFICATION_BASELINE_LOCAL];
    X_GEN_TAC `W:(I)layout#(idx->A)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p1:((I->num)+(I option))layout#(idx->A)->real`;
                   `p2:((I->num)+(I option))layout#(idx->A)->real`;
                   `tr_schanuel_cube_boundary (iota:I->bool) r`;
                   `tr_schanuel_cube_far:I->(I->num)+(I option)`;
                   `W:(I)layout#(idx->A)`]
      TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_PULL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      TRANS_TAC SUBSET_TRANS `IMAGE (tr_schanuel_cube_far:I->(I->num)+(I option)) iota` THEN
      ASM_SIMP_TAC[IMAGE_SUBSET; SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_far;
        TR_SCHANUEL_CUBE_DISP_FAR_IN];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_MOTION = prove
 (`!(k:A ring) (p:(X)layout#(idx->A)->real) (iota:I->bool)
    (Ls:(I)layout#(idx->A)->bool) A (f:I->X) g W.
        tr_schanuel_tensor_price_is_price k p /\ FINITE iota /\ FINITE Ls /\
        (!x. x IN Ls
             ==> x IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_supp k x SUBSET iota) /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        W IN Ls
        ==> tr_schanuel_tensor_price_price_pull k p f W <=
            tr_schanuel_tensor_price_price_pull k p g W +
            sum iota (\i. tr_schanuel_tensor_price_price_d k p (f i) (g i)) * A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(W:(I)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                tr_schanuel_tensor_price_obj_supp k W SUBSET iota`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum iota (\i. tr_schanuel_tensor_price_price_d k
                  (p:(X)layout#(idx->A)->real) ((f:I->X) i) (g i))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_bits (tr_tensor_layout_fmt (FST (W:(I)layout#(idx->A)))) <= A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum Ls (\x:(I)layout#(idx->A). tr_tensor_bits (tr_tensor_layout_fmt (FST x)))` THEN
    ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `W = tr_schanuel_tensor_price_obj_zero (k:A ring):(I)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ZERO;
      REAL_LE_MUL; TR_TENSOR_BITS_NONNEG];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(X)layout#(idx->A)->real`; `W:(I)layout#(idx->A)`;
                 `iota:I->bool`; `f:I->X`; `g:I->X`] TR_SCHANUEL_TENSOR_PRICE_PRICE_MOVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_obj_supp];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> x <= y + b ==> x <= y + c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_FRAME = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r A r b (mm:X metric)
    (p:(X)layout#(idx->A)->real) (a:(I->num)+(I option)->X) m g FF.
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        &0 <= A /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
        tr_schanuel_cube_frame_bill_bound iota v
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
        tr_schanuel_cube_geodesic_geometry k (:X) (:X+I) /\
        tr_schanuel_cat_space mm /\ tr_schanuel_tensor_price_is_price k p /\
        (!x y. x IN mspace mm /\ y IN mspace mm
               ==> tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y)) /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k p a) /\
        tr_schanuel_cube_frame iota v r b
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) mm m g FF /\
        (!i. i IN iota ==> FF i = a (INR (SOME i)))
        ==> ?err:(I->num)->real.
              (!x. &0 <= err x) /\
              sum (tr_schanuel_cube_grid iota m) err /
              &(CARD (tr_schanuel_cube_grid iota m)) <= &1 / &2 /\
              !x. tr_schanuel_cube_challenge_price k H v TT <=
                  &(tr_schanuel_cube_n r b) *
                  tr_schanuel_tensor_price_price_pull k p
                    (tr_schanuel_cube_stencil g x) TT + err x /\
                  !W. W IN Ls
                      ==> &(tr_schanuel_cube_n r b) *
                          tr_schanuel_tensor_price_price_pull k p
                            (tr_schanuel_cube_stencil g x) W <=
                          tr_schanuel_cube_challenge_price k H v W + err x`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `tol = tr_schanuel_cube_tol (iota:I->bool) v
                      (tr_schanuel_cube_challenge_allowance (k:A ring) iota
                         (H:(real^2)layout#(idx->A)->real) v (TT:(I)layout#(idx->A)))
                      (tr_schanuel_cube_batch_h r)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_frame]) THEN
  EXISTS_TAC `\x:I->num. &1 / &4 + tr_schanuel_cube_frame_bill (iota:I->bool) (v:I->real^2) r b
                (mm:X metric) (g:(I->num)->X) (FF:I->X) x * A` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; TR_SCHANUEL_CUBE_FRAME_BILL_NONNEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
      TR_SCHANUEL_CUBE_FRAME_BILL_AVG)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_FRAME_M_POS) THEN
    SUBGOAL_THEN `&0 < &(CARD(tr_schanuel_cube_grid (iota:I->bool) m))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; EXP_EQ_0; TR_SCHANUEL_CUBE_CARD_GRID] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_RMUL; REAL_LE_LDIV_EQ; TR_SCHANUEL_CUBE_CARD_GRID] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `!bb. s * a <= (bb * c) * a /\ (bb * a) * c <= &1 / &4 * c
           ==> c * &1 / &4 + s * a <= &1 / &2 * c`) THEN
    EXISTS_TAC `tr_schanuel_cube_frame_bill_bound (iota:I->bool) v tol` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `x:I->num` THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_DISP_N_POS) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_TIME) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_FRAME_N_MUL_TIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = tr_schanuel_cube_n r b` THEN
  ABBREV_TAC `tm = tr_schanuel_cube_frame_time r b` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `FF' = \i:I. if i IN iota then (FF:I->X) i else g (x:I->num)` THEN
  ABBREV_TAC `y' = \i:I. tr_schanuel_cat_chord (mm:X metric) (g (x:I->num)) (FF' i) tm` THEN
  SUBGOAL_THEN `!i:I. (y':I->X) i IN mspace mm` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CAT_CHORD_IN_MSPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:I. i IN iota ==> (y':I->X) i = tr_schanuel_cube_frame_y r b mm g FF x i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_cube_frame_y];
    ALL_TAC] THEN
  SUBGOAL_THEN `!W:(I)layout#(idx->A). W IN Ls
                  ==> &N * tr_schanuel_tensor_price_price_pull (k:A ring)
                             (p:(X)layout#(idx->A)->real) (y':I->X) W <=
                      tr_schanuel_cube_challenge_price k (H:(real^2)layout#(idx->A)->real) v W + eta_r`
  ASSUME_TAC THENL
   [X_GEN_TAC `W:(I)layout#(idx->A)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mm:X metric`; `p:(X)layout#(idx->A)->real`;
                   `(\i:I. (g:(I->num)->X) x)`; `FF':I->X`; `tm:real`; `W:(I)layout#(idx->A)`]
      TR_SCHANUEL_CUBE_GEODESIC_CHORD) THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY; TR_SCHANUEL_TENSOR_PRICE_PRICE_COLOCATE;
      REAL_MUL_RZERO; REAL_ADD_LID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `tr_schanuel_tensor_price_obj_map (k:A ring) (FF':I->X) (W:(I)layout#(idx->A)) =
                  tr_schanuel_tensor_price_obj_map k
                    (\i. (a:(I->num)+(I option)->X) (tr_schanuel_cube_far i)) W`
    SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR; tr_schanuel_cube_far];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [tr_schanuel_cube_challenge_near]) THEN
    DISCH_THEN(MP_TAC o SPEC `W:(I)layout#(idx->A)`) THEN
    ASM_REWRITE_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
                  rhs(concl th) = `tr_schanuel_cube_batch_h r`)) THEN
    DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&N * tm * (p:(X)layout#(idx->A)->real)
      (tr_schanuel_tensor_price_obj_map k (\i. (a:(I->num)+(I option)->X) (tr_schanuel_cube_far i))
      W)` THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N * sum iota (\i. tr_schanuel_tensor_price_price_d (k:A ring)
                   (p:(X)layout#(idx->A)->real) (tr_schanuel_cube_stencil (g:(I->num)->X) x i)
                   ((y':I->X) i)) <=
                tr_schanuel_cube_frame_bill iota v r b mm g FF x /\
                &N * sum iota (\i. tr_schanuel_tensor_price_price_d k p ((y':I->X) i)
                   (tr_schanuel_cube_stencil g x i)) <=
                tr_schanuel_cube_frame_bill iota v r b mm g FF x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sum iota (\i. tr_schanuel_tensor_price_price_d (k:A ring)
                    (p:(X)layout#(idx->A)->real) ((y':I->X) i)
                    (tr_schanuel_cube_stencil (g:(I->num)->X) x i)) =
                  sum iota (\i. tr_schanuel_tensor_price_price_d k p
                    (tr_schanuel_cube_stencil g x i) (y' i))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[SUM_EQ; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SYMM];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN TRANS_TAC REAL_LE_TRANS `sum (iota:I->bool) (\i. tr_schanuel_cube_frame_loss
      r b (mm:X metric) (g:(I->num)->X) (FF:I->X) (x:I->num) i)` THEN
    ASM_SIMP_TAC[SUM_LMUL; REAL_EQ_IMP_LE; tr_schanuel_cube_frame_loss;
      tr_schanuel_cube_stencil; TR_SCHANUEL_CUBE_FRAME_LOSS_LE_BILL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(f:I->X) (g':I->X) W. W IN Ls
       ==> &N * tr_schanuel_tensor_price_price_pull (k:A ring) (p:(X)layout#(idx->A)->real) f W <=
           &N * tr_schanuel_tensor_price_price_pull k p g' W +
           (&N * sum iota (\i. tr_schanuel_tensor_price_price_d k p (f i) (g' i))) * A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_ADD_LDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_MOTION THEN
    EXISTS_TAC `Ls:(I)layout#(idx->A)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `W:(I)layout#(idx->A)` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&N * tr_schanuel_tensor_price_price_pull (k:A ring)
      (p:(X)layout#(idx->A)->real) (y':I->X) W + (&N * sum iota (\i.
      tr_schanuel_tensor_price_price_d k p (tr_schanuel_cube_stencil (g:(I->num)->X) x i) (y' i))) *
      A` THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= p + eta_r /\ eta_r <= &1 / &4 /\ b <= c
                             ==> a + b <= p + &1 / &4 + c`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL]] THEN
  DISJ_CASES_TAC(SPECL [`tr_schanuel_cube_frame_bill (iota:I->bool) v r b (mm:X metric) g FF
                           (x:I->num)`; `eta_r pow 2`] REAL_LE_TOTAL) THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH `c <= eta_r pow 2 * A /\ eta_r pow 2 * A <= b * A /\ &0 <= n
                             ==> c <= n + &1 / &4 + b * A`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; TR_SCHANUEL_CUBE_SCAFFOLD_PULL_NONNEG]] THEN
  FIRST_ASSUM(MP_TAC o SPEC `tr_schanuel_tensor_price_price_scale (k:A ring)
      (tr_schanuel_tensor_price_price_pull k (p:(X)layout#(idx->A)->real) (y':I->X)) (&N)` o
      GEN_REWRITE_RULE I [tr_schanuel_cube_certified]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_SCALE; TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
      REAL_POS; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_SCALE; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(INST [`tol:real`,`t:real`] (SPEC_ALL TR_SCHANUEL_CUBE_FRAME_PAIR_LE_BILL)) THEN
      ASM_REWRITE_TAC[tr_schanuel_cube_frame_pair] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`&N * mdist (mm:X metric)
                        (tr_schanuel_cube_frame_y r b mm g FF x i,
                         tr_schanuel_cube_frame_y r b mm g FF (x:I->num) (j:I)) -
                      dist((v:I->real^2) i,v j)`; `eta_r:real`] REAL_LE_SQUARE_ABS) THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < eta_r ==> abs eta_r = eta_r`] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `w:(I)layout#(idx->A)` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY;
        GSYM tr_schanuel_cube_challenge_price]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SCALE_APPLY; tr_schanuel_cube_challenge_price] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y':I->X`; `tr_schanuel_cube_stencil (g:(I->num)->X) x`] o
              C MATCH_MP (ASSUME `(TT:(I)layout#(idx->A)) IN Ls`)) THEN
  MATCH_MP_TAC(REAL_ARITH
   `d * a <= b * a
    ==> y <= s + d * a ==> p - &1 / &8 <= y ==> p <= s + &1 / &4 + b * a`) THEN
  ASM_SIMP_TAC[REAL_LE_RMUL]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_BOUNDED = prove
 (`!(k:A ring) (q:(S)layout#(idx->A)->real) (s:S->bool).
        tr_schanuel_tensor_price_is_price k q /\ FINITE s /\ ~(s = {})
        ==> ?q'. tr_schanuel_tensor_price_is_price k q' /\
                 (?M. !a b. tr_schanuel_tensor_price_price_d k q' a b <= M) /\
                 !x. x IN tr_schanuel_tensor_price_obj k /\
                     tr_schanuel_tensor_price_obj_supp k x SUBSET s
                     ==> q' x = q x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `w0:S` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `rho = \w:S. if w IN s then w else w0` THEN
  EXISTS_TAC `tr_schanuel_tensor_price_price_pull (k:A ring) (q:(S)layout#(idx->A)->real) (rho:S->S)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL] THEN
  SUBGOAL_THEN `!w:S. (rho:S->S) w IN s` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `sum s (\u:S. sum s (\v. tr_schanuel_tensor_price_price_d (k:A ring)
                  (q:(S)layout#(idx->A)->real) u v))` THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL] THEN
    REPEAT GEN_TAC THEN
    TRANS_TAC REAL_LE_TRANS `sum s (\v:S. tr_schanuel_tensor_price_price_d (k:A ring)
      (q:(S)layout#(idx->A)->real) ((rho:S->S) (a:S)) v)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_CUBE_DISP_TERM_LE_SUM; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG];
      MP_TAC(ISPECL [`\u:S. sum s (\v:S. tr_schanuel_tensor_price_price_d (k:A ring)
                      (q:(S)layout#(idx->A)->real) u v)`; `s:S->bool`;
                     `(rho:S->S) a`] TR_SCHANUEL_CUBE_DISP_TERM_LE_SUM) THEN
      ASM_SIMP_TAC[SUM_POS_LE; TR_SCHANUEL_TENSOR_PRICE_PRICE_D_NONNEG]];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
    SUBGOAL_THEN `tr_schanuel_tensor_price_obj_map (k:A ring) (rho:S->S) x =
                  tr_schanuel_tensor_price_obj_map k (\s. s) x` SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR];
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]]]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_SITES_FINITE = prove
 (`!(iota:I->bool) r b.
        FINITE iota
        ==> FINITE (tr_schanuel_cube_sites iota r b) /\
            ~(tr_schanuel_cube_sites iota r b = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num` o MATCH_MP
              TR_SCHANUEL_CUBE_SCAFFOLD_BOUNDARY_FINITE) THEN
  ASM_SIMP_TAC[tr_schanuel_cube_sites; tr_schanuel_cube_hidden; FINITE_UNION; FINITE_IMAGE;
    TR_SCHANUEL_CUBE_SCAFFOLD_FINITE_BOX] THEN
  SET_TAC[]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_HULL = prove
 (`!(k:A ring) (iota:I->bool) r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term)
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        FINITE iota /\ tr_schanuel_tensor_price_is_price k q
        ==> ?(mm:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)metric)
             p a f.
              tr_schanuel_cat_space mm /\ tr_schanuel_tensor_price_is_price k p /\
              (!x y. x IN mspace mm /\ y IN mspace mm
                     ==> tr_schanuel_tensor_price_price_d k p x y = mdist mm (x,y)) /\
              (!z. a z IN mspace mm) /\ (!x. f x IN mspace mm) /\
              (!x. x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k x SUBSET
                   tr_schanuel_cube_sites iota r b
                   ==> tr_schanuel_tensor_price_price_pull k p
                         (tr_schanuel_cube_fill a f) x = q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
                 `tr_schanuel_cube_sites (iota:I->bool) r b`]
    TR_SCHANUEL_CUBE_AMPLIFICATION_BOUNDED) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_AMPLIFICATION_SITES_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q':(((I->num)+(I option))+(I->num))layout#(idx->A)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `M:real`) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q':(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
                 `M:real`] TR_SCHANUEL_CUBE_GEODESIC_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)metric`
    (X_CHOOSE_THEN `p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`
      (X_CHOOSE_THEN `t:((I->num)+(I option))+(I->num)->
                        (((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`
        STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`mm:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)metric`;
    `p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`;
    `\z:(I->num)+(I option). (t:((I->num)+(I option))+(I->num)->
                        (((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool) (INL z)`;
    `\x:I->num. (t:((I->num)+(I option))+(I->num)->
                        (((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool) (INR x)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `tr_schanuel_cube_fill
                  (\z:(I->num)+(I option). (t:((I->num)+(I option))+(I->num)->
                        (((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool) (INL z))
                  (\x:I->num. t (INR x)) = t` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; tr_schanuel_cube_fill; tr_schanuel_cube_sum_elim];
    ASM_SIMP_TAC[]]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_CORE_REAL = prove
 (`!(iota:I->bool) r b.
        FINITE iota /\ ~(iota = {}) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b
        ==> &(CARD (tr_schanuel_cube_grid iota (tr_schanuel_cube_core r b))) =
            &(tr_schanuel_cube_n r b) * &(tr_schanuel_cube_j iota r b) *
            (&1 - tr_schanuel_cube_batch_h r) pow (CARD iota)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CARD_GRID; tr_schanuel_cube_j; GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_DIV_N) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_DISP_N_POS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `1 <= CARD(iota:I->bool)` MP_TAC THENL
   [ASM_SIMP_TAC[LE_1; CARD_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`CARD(iota:I->bool)`,`c:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ARITH; SUC_SUB1] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&(tr_schanuel_cube_core r b) =
                &(tr_schanuel_cube_n r b) * (&1 - tr_schanuel_cube_batch_h r)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `0 < tr_schanuel_cube_n r b` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_POW_MUL; real_pow] THEN REAL_ARITH_TAC]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_TILE_ARITH_LEMMA = prove
 (`!n j w c p s e.
        &0 < n /\ &0 <= j /\ c = n * j * w /\ c * p <= n * s + e /\
        e <= &1 / &2 * c /\ p - &3 / &4 <= w * (p - &1 / &2)
        ==> j * (p - &3 / &4) <= s`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  TRANS_TAC REAL_LE_TRANS `j * w * (p - &1 / &2)` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [GSYM(MATCH_MP REAL_LE_LMUL_EQ th)]) THEN
  ASM_REAL_ARITH_TAC);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA = prove
 (`!(k:A ring) (s:S->bool) (t:T->bool).
        tr_schanuel_cube_geodesic_geometry k s t ==> field k`,
  SIMP_TAC[tr_schanuel_cube_geodesic_geometry]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_TILE_BOUND = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r A r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        &0 <= A /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
        tr_schanuel_cube_frame_bill_bound iota v
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
        tr_schanuel_cube_challenge_price k H v TT - &3 / &4 <=
        (&1 - tr_schanuel_cube_batch_h r) pow (CARD iota) *
        (tr_schanuel_cube_challenge_price k H v TT - &1 / &2) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term)
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)
          (:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k q INL) /\
        q (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k iota r b)) <=
        &(tr_schanuel_cube_j iota r b) *
        (tr_schanuel_cube_baseline k iota r (tr_schanuel_tensor_price_price_pull k q INL) +
         tr_schanuel_cube_challenge_price k H v TT)
        ==> &(tr_schanuel_cube_j iota r b) *
            (tr_schanuel_cube_challenge_price k H v TT - &3 / &4) <=
            sum (tr_schanuel_cube_tile iota r b)
              (\x. q (tr_schanuel_cube_device_place (:(I->num)+(I option)) k
                        tr_schanuel_cube_place x TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_AMPLIFICATION_HULL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)metric`
   (X_CHOOSE_THEN
    `p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`
     (X_CHOOSE_THEN
      `a:(I->num)+(I option)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`
       (X_CHOOSE_THEN
        `f:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`
         STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `tr_schanuel_cube_challenge_near (k:A ring) (iota:I->bool)
      (H:(real^2)layout#(idx->A)->real) (v:I->real^2) (Ls:(I)layout#(idx->A)->bool) eta_r r
      (tr_schanuel_tensor_price_price_pull k
        (tr_schanuel_tensor_price_price_pull k
          (p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#
             (idx->A)->real)
          (tr_schanuel_cube_fill a f)) INL)`
  MP_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_NEAR_LOCAL THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_pull k
                  (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real) INL` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP;
      tr_schanuel_cube_sites] THEN ASM SET_TAC[];
    REWRITE_TAC[TR_SCHANUEL_CUBE_BOUNDARY_FILL] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`;
    `mm:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)metric`;
    `a:(I->num)+(I option)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`;
    `tr_schanuel_cube_challenge_allowance (k:A ring) iota (H:(real^2)layout#(idx->A)->real) v
       (TT:(I)layout#(idx->A))`;
    `f:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`]
    TR_SCHANUEL_CUBE_NET_LOWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CHALLENGE_ALLOWANCE_NONNEG] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_CUBE_CHALLENGE_NEAR_NET];
      ALL_TAC] THEN
    X_GEN_TAC `x:I->num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CHALLENGE_NEAR_CLOSE) THEN
    ASM_REWRITE_TAC[tr_schanuel_cube_hidden] THEN
    MP_TAC(ISPECL [`k:A ring`;
       `tr_schanuel_tensor_price_price_pull k
          (p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real)
          (tr_schanuel_cube_fill
            (a:(I->num)+(I option)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)
            (f:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool))`;
       `q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real`;
       `tr_schanuel_cube_sites (iota:I->bool) r b`;
       `(INR x):((I->num)+(I option))+(I->num)`;
       `(INL (tr_schanuel_cube_mark (iota:I->bool) r b x)):((I->num)+(I option))+(I->num)`]
      TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_D) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_cube_sites; tr_schanuel_cube_hidden; IN_IMAGE;
       TR_SCHANUEL_CUBE_DISP_MARK_IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_D_PULL; tr_schanuel_cube_fill;
      tr_schanuel_cube_sum_elim];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`
    (X_CHOOSE_THEN `FF:I->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`
      STRIP_ASSUME_TAC)) THEN
  MP_TAC(INST [`tr_schanuel_cube_core r b`,`m:num`] (SPEC_ALL (INST_TYPE
   [`:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`,`:X`]
   TR_SCHANUEL_CUBE_AMPLIFICATION_FRAME))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `err:(I->num)->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_AMPLIFICATION_CORE_REAL) THEN
  MP_TAC(ISPECL [`iota:I->bool`; `tr_schanuel_cube_core r b`] TR_SCHANUEL_CUBE_CARD_GRID) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_DISP_N_POS) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_CORE_L) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_L_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = tr_schanuel_cube_grid (iota:I->bool) (tr_schanuel_cube_core r b)` THEN
  SUBGOAL_THEN `&0 < &(CARD(G:(I->num)->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sum (tr_schanuel_cube_tile iota r b)
        (\x. (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real)
               (tr_schanuel_cube_device_place (:(I->num)+(I option)) k tr_schanuel_cube_place x TT)) =
      sum (tr_schanuel_cube_grid iota (tr_schanuel_cube_n r b))
        (\x. tr_schanuel_tensor_price_price_pull k
               (p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real)
               (tr_schanuel_cube_stencil
                 (f:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool) x) TT)`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_schanuel_cube_tile] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `x:I->num` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
       `p:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`;
       `a:(I->num)+(I option)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`;
       `f:(I->num)->(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool`;
       `x:I->num`; `TT:(I)layout#(idx->A)`] TR_SCHANUEL_CUBE_TILE_FILL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP; SUBSET; FORALL_IN_IMAGE; tr_schanuel_cube_sites;
      tr_schanuel_cube_hidden] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE; UNWIND_THM1] THEN
    UNDISCH_TAC `(x:I->num) IN tr_schanuel_cube_grid iota (tr_schanuel_cube_n r b)` THEN
    REWRITE_TAC[TR_SCHANUEL_CUBE_MEM_GRID; TR_SCHANUEL_CUBE_MEM_BOX; tr_schanuel_cube_place;
                tr_schanuel_cube_step] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum G (\x. tr_schanuel_tensor_price_price_pull k (p:((((I->num)+(I
    option))+(I->num))tr_schanuel_cube_geodesic_term->bool)layout# (idx->A)->real)
    (tr_schanuel_cube_stencil (g:(I->num)->(((I->num)+(I
    option))+(I->num))tr_schanuel_cube_geodesic_term->bool) x) TT)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "G" THEN MATCH_MP_TAC TR_SCHANUEL_CUBE_SMOOTH_SUM THEN
    ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_TILE_ARITH_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`&(tr_schanuel_cube_n r b)`; `(&1 - tr_schanuel_cube_batch_h r) pow CARD(iota:I->bool)`;
    `&(CARD(G:(I->num)->bool))`; `sum G (err:(I->num)->real)`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_POS; GSYM REAL_LE_LDIV_EQ; GSYM SUM_CONST; GSYM SUM_LMUL;
               GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_LOWER = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r A r b
    (q:(((I->num)+(I option))+(I->num))layout#(idx->A)->real).
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        &0 <= A /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
        tr_schanuel_cube_frame_bill_bound iota v
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
        tr_schanuel_cube_challenge_price k H v TT - &3 / &4 <=
        (&1 - tr_schanuel_cube_batch_h r) pow (CARD iota) *
        (tr_schanuel_cube_challenge_price k H v TT - &1 / &2) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term)
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)
          (:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_tensor_price_is_price k q /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k q INL)
        ==> &(tr_schanuel_cube_j iota r b) *
            (tr_schanuel_cube_baseline k iota r (tr_schanuel_cube_challenge_ref k iota r H v) +
             tr_schanuel_cube_challenge_price k H v TT - &1) <=
            q (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k iota r b)) +
            sum (tr_schanuel_cube_tile iota r b)
              (\x. q (tr_schanuel_cube_device_place (:(I->num)+(I option)) k
                        tr_schanuel_cube_place x TT))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_EXPENSE_GE) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_CUBE_AMPLIFICATION_TILE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= j /\ &0 <= s /\ j * (b0 + p - &1) <= j * (b1 + p - &3 / &4)
    ==> (e <= j * (b1 + p) ==> j * (p - &3 / &4) <= s)
        ==> j * b1 <= e ==> j * (b0 + p - &1) <= e + s`) THEN
  ASM_SMT_TAC[SUM_POS_LE; TR_SCHANUEL_TENSOR_PRICE_PRICE_NONNEG;
    tr_schanuel_cube_device_place; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; REAL_LE_LMUL;
    tr_schanuel_cube_challenge_near]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_UPPER = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r A r b
    (t:idx->bool) (f:(I->num)+(I option)->idx) (p:(idx)layout#(idx->A)->real).
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        &0 <= A /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
        tr_schanuel_cube_frame_bill_bound iota v
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term) (:(idx)tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+(((I->num)+(I option))+(I->num))) /\
        FINITE t /\ ~(t = {}) /\
        (!a. a IN tr_schanuel_cube_boundary iota r ==> f a IN t) /\
        tr_schanuel_tensor_price_is_price k p /\
        tr_schanuel_cube_challenge_near k iota H v Ls eta_r r
          (tr_schanuel_tensor_price_price_pull k p f)
        ==> ?q':(idx+(I->num))layout#(idx->A)->real.
              tr_schanuel_tensor_price_is_price k q' /\
              (!x. x IN tr_schanuel_tensor_price_obj k /\
                   tr_schanuel_tensor_price_obj_supp k x SUBSET t
                   ==> tr_schanuel_tensor_price_price_pull k q' INL x = p x) /\
              tr_schanuel_tensor_price_price_pull k q'
                (tr_schanuel_cube_sum_map f (\x:I->num. x))
                (tr_schanuel_tensor_price_raw_obj k (tr_schanuel_cube_scaffold k iota r b)) <=
              &(tr_schanuel_cube_j iota r b) *
              (tr_schanuel_cube_baseline k iota r
                 (tr_schanuel_cube_challenge_ref k iota r H v) + &1) /\
              ?e:(I->num)->real.
                (!i. i IN tr_schanuel_cube_tile iota r b ==> &0 <= e i) /\
                sum (tr_schanuel_cube_tile iota r b) e <=
                &(tr_schanuel_cube_n r b) * &(tr_schanuel_cube_j iota r b) /\
                (!i W. i IN tr_schanuel_cube_tile iota r b /\ W IN Ls
                       ==> &(tr_schanuel_cube_n r b) *
                           tr_schanuel_tensor_price_price_pull k q'
                             (tr_schanuel_cube_sum_map f (\x:I->num. x))
                             (tr_schanuel_cube_device_place (:(I->num)+(I option)) k
                                tr_schanuel_cube_place i W)
                           <= tr_schanuel_tensor_price_price_pull k H v W + e i)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
   FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA) THEN
   MP_TAC(ISPECL [`k:A ring`; `p:(idx)layout#(idx->A)->real`; `t:idx->bool`]
     TR_SCHANUEL_CUBE_AMPLIFICATION_BOUNDED) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `p0:(idx)layout#(idx->A)->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `M:real`) ASSUME_TAC))) THEN
   MP_TAC(ISPECL [`k:A ring`; `p0:(idx)layout#(idx->A)->real`; `M:real`]
     TR_SCHANUEL_CUBE_GEODESIC_REALIZE) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `mm:((idx)tr_schanuel_cube_geodesic_term->bool)metric`
    (X_CHOOSE_THEN `pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`
      (X_CHOOSE_THEN `km:idx->(idx)tr_schanuel_cube_geodesic_term->bool` STRIP_ASSUME_TAC))) THEN
   ABBREV_TAC `Am = \a:(I->num)+(I option). (km:idx->(idx)tr_schanuel_cube_geodesic_term->bool) (f a)` THEN
   SUBGOAL_THEN `tr_schanuel_tensor_price_price_pull k
                   (pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real) Am =
                 tr_schanuel_tensor_price_price_pull k (p0:(idx)layout#(idx->A)->real)
                   (f:(I->num)+(I option)->idx)` ASSUME_TAC THENL
    [EXPAND_TAC "Am" THEN ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `tr_schanuel_cube_challenge_near (k:A ring) (iota:I->bool)
                   (H:(real^2)layout#(idx->A)->real) (v:I->real^2) (Ls:(I)layout#(idx->A)->bool) eta_r r
                   (tr_schanuel_tensor_price_price_pull k
                     (pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real)
                     (Am:(I->num)+(I option)->(idx)tr_schanuel_cube_geodesic_term->bool))`
   (LABEL_TAC "near") THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_NEAR_LOCAL THEN
    EXISTS_TAC `tr_schanuel_tensor_price_price_pull k (p:(idx)layout#(idx->A)->real)
                  (f:(I->num)+(I option)->idx)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:((I->num)+(I option))layout#(idx->A)` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TR_SCHANUEL_CUBE_AMPLIFICATION_LOCAL_PULL THEN
    EXISTS_TAC `t:idx->bool` THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!a. (Am:(I->num)+(I option)->(idx)tr_schanuel_cube_geodesic_term->bool) a IN
                     mspace (mm:((idx)tr_schanuel_cube_geodesic_term->bool)metric)` ASSUME_TAC THENL
    [EXPAND_TAC "Am" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`iota:I->bool`; `r:num`; `b:num`; `v:I->real^2`;
                  `mm:((idx)tr_schanuel_cube_geodesic_term->bool)metric`;
                  `Am:(I->num)+(I option)->(idx)tr_schanuel_cube_geodesic_term->bool`;
                  `tr_schanuel_cube_challenge_allowance (k:A ring) iota (H:(real^2)layout#(idx->A)->real) v
                     (TT:(I)layout#(idx->A))`]
     TR_SCHANUEL_CUBE_NET_UPPER) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[TR_SCHANUEL_CUBE_CHALLENGE_ALLOWANCE_NONNEG; TR_SCHANUEL_CUBE_CHALLENGE_NEAR_NET];
     ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `g:(I->num)->(idx)tr_schanuel_cube_geodesic_term->bool`
     (X_CHOOSE_THEN `FF:I->(idx)tr_schanuel_cube_geodesic_term->bool` STRIP_ASSUME_TAC)) THEN
   MP_TAC(INST
    [`pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`,
     `p:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real`;
     `Am:(I->num)+(I option)->(idx)tr_schanuel_cube_geodesic_term->bool`,
     `a:(I->num)+(I option)->(idx)tr_schanuel_cube_geodesic_term->bool`;
     `tr_schanuel_cube_n r b`,`m:num`]
    (SPEC_ALL (INST_TYPE [`:(idx)tr_schanuel_cube_geodesic_term->bool`,`:X`]
       TR_SCHANUEL_CUBE_AMPLIFICATION_FRAME))) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `err:(I->num)->real` STRIP_ASSUME_TAC)) THEN
  (EXISTS_TAC `tr_schanuel_tensor_price_price_pull (k:A ring)
                 (pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real)
                 (tr_schanuel_cube_sum_elim (km:idx->(idx)tr_schanuel_cube_geodesic_term->bool)
                    (g:(I->num)->(idx)tr_schanuel_cube_geodesic_term->bool))` THEN
   ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL;
     GSYM TR_SCHANUEL_TENSOR_PRICE_PRICE_PULL_COMP] THEN
   SUBGOAL_THEN `(\s:idx. tr_schanuel_cube_sum_elim (km:idx->(idx)tr_schanuel_cube_geodesic_term->bool)
                    (g:(I->num)->(idx)tr_schanuel_cube_geodesic_term->bool) (INL s)) = km`
   SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; tr_schanuel_cube_sum_elim]; ALL_TAC] THEN
   SUBGOAL_THEN `(\s. tr_schanuel_cube_sum_elim (km:idx->(idx)tr_schanuel_cube_geodesic_term->bool)
                    (g:(I->num)->(idx)tr_schanuel_cube_geodesic_term->bool)
                    (tr_schanuel_cube_sum_map (f:(I->num)+(I option)->idx) (\x:I->num. x) s)) =
                 tr_schanuel_cube_fill Am g`
   SUBST1_TAC THENL
    [EXPAND_TAC "Am" THEN
     REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; tr_schanuel_cube_sum_elim; tr_schanuel_cube_sum_map;
                 tr_schanuel_cube_fill];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[]) THEN
  (CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(tr_schanuel_cube_j (iota:I->bool) r b) * tr_schanuel_cube_baseline
      (k:A ring) iota r (tr_schanuel_tensor_price_price_pull k
      (pm:((idx)tr_schanuel_cube_geodesic_term->bool)layout#(idx->A)->real) (Am:(I->num)+(I
      option)->(idx)tr_schanuel_cube_geodesic_term->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_CUBE_SMOOTH_EXPENSE THEN
      EXISTS_TAC `mm:((idx)tr_schanuel_cube_geodesic_term->bool)metric` THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[REAL_LE_LMUL; tr_schanuel_cube_challenge_near]];
    ALL_TAC]) THEN
  (EXISTS_TAC `err:(I->num)->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_CUBE_TILES; TR_SCHANUEL_CUBE_DISP_N_POS; TR_SCHANUEL_CUBE_J_POS;
     LT_MULT; tr_schanuel_cube_tile; REAL_LE_LDIV_EQ; REAL_OF_NUM_MUL];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_TILE_FILL; tr_schanuel_cube_challenge_price]]));;

let TR_SCHANUEL_CUBE_AMPLIFICATION_GOOD = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r A r b
   .
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r /\
        &0 <= A /\
        sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
        tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
        tr_schanuel_cube_frame_bill_bound iota v
          (tr_schanuel_cube_tol iota v
             (tr_schanuel_cube_challenge_allowance k iota H v TT)
             (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
        tr_schanuel_cube_challenge_price k H v TT - &3 / &4 <=
        (&1 - tr_schanuel_cube_batch_h r) pow (CARD iota) *
        (tr_schanuel_cube_challenge_price k H v TT - &1 / &2) /\
        tr_schanuel_cube_batch r /\ tr_schanuel_cube_batch b /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term)
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)
          (:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term) (:(idx)tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+(((I->num)+(I option))+(I->num)))
        ==> tr_schanuel_cube_good k H (tr_schanuel_cube_boundary iota r)
              {p | tr_schanuel_cube_challenge_near k iota H v Ls eta_r r p}
              (tr_schanuel_cube_baseline k iota r (tr_schanuel_cube_challenge_ref k iota r H v))
              (tr_schanuel_cube_budget iota r) v TT Ls
              (tr_schanuel_cube_n r b) (tr_schanuel_cube_j iota r b)
              (tr_schanuel_cube_tile iota r b) tr_schanuel_cube_place
              (tr_schanuel_cube_scaffold k iota r b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA) THEN
  REWRITE_TAC[tr_schanuel_cube_good; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_SPARSE THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM tr_schanuel_cube_challenge_price;
      TR_SCHANUEL_CUBE_AMPLIFICATION_LOWER];
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_AMPLIFICATION_UPPER];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_CUBE_ROUGH THEN ASM_REWRITE_TAC[]]);;

let TR_SCHANUEL_CUBE_AMPLIFICATION_PREP = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r.
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r
        ==> ?A r. &0 <= A /\
                  sum Ls (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x))) <= A /\
                  tr_schanuel_cube_challenge_price k H v TT <= eta_r pow 2 * A /\
                  tr_schanuel_cube_frame_bill_bound iota v
                    (tr_schanuel_cube_tol iota v
                       (tr_schanuel_cube_challenge_allowance k iota H v TT)
                       (tr_schanuel_cube_batch_h r)) * A <= &1 / &4 /\
                  tr_schanuel_cube_challenge_price k H v TT - &3 / &4 <=
                  (&1 - tr_schanuel_cube_batch_h r) pow (CARD iota) *
                  (tr_schanuel_cube_challenge_price k H v TT - &1 / &2) /\
                  tr_schanuel_cube_batch r`,
  (REPEAT GEN_TAC THEN DISCH_TAC THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
   ABBREV_TAC `P = tr_schanuel_cube_challenge_price (k:A ring)
                   (H:(real^2)layout#(idx->A)->real) (v:I->real^2) (TT:(I)layout#(idx->A))` THEN
   ABBREV_TAC `S0 = sum (Ls:(I)layout#(idx->A)->bool)
                      (\x. tr_tensor_bits (tr_tensor_layout_fmt (FST x)))` THEN
   SUBGOAL_THEN `&0 <= S0` ASSUME_TAC THENL
    [EXPAND_TAC "S0" THEN MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[TR_TENSOR_BITS_NONNEG];
     ALL_TAC] THEN
   SUBGOAL_THEN `&0 < eta_r pow 2` ASSUME_TAC THENL
    [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
   EXISTS_TAC `max S0 (P / eta_r pow 2)` THEN
   ABBREV_TAC `A = max S0 (P / eta_r pow 2)` THEN
   SUBGOAL_THEN `&0 <= A /\ S0 <= A /\ P <= eta_r pow 2 * A` STRIP_ASSUME_TAC THENL
    [ASM_SMT_TAC[REAL_DIV_LMUL; REAL_LE_LMUL];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[]) THEN
  (REWRITE_TAC[tr_schanuel_cube_tol] THEN
   ABBREV_TAC `K = &2 * tr_schanuel_cube_challenge_allowance (k:A ring) (iota:I->bool)
                     (H:(real^2)layout#(idx->A)->real) v (TT:(I)layout#(idx->A)) + &2 +
                   &4 * tr_schanuel_cube_extent iota v` THEN
   MP_TAC TR_SCHANUEL_CUBE_BATCH_TENDSTO_H THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `((\n. tr_schanuel_cube_frame_bill_bound (iota:I->bool) v
                    (tr_schanuel_cube_batch_h (tr_schanuel_cube_batch_of n) * K) * A) ---> &0)
                 sequentially` ASSUME_TAC THENL
    [(SUBGOAL_THEN `&0 = tr_schanuel_cube_frame_bill_bound (iota:I->bool) v (&0 * K) * A`
     SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO; TR_SCHANUEL_CUBE_FRAME_BILL_BOUND_ZERO]; ALL_TAC]) THEN
     MATCH_MP_TAC REALLIM_RMUL THEN MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_CUBE_FRAME_CONTINUOUS_BILL_BOUND;
       REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV; ETA_AX];
      MATCH_MP_TAC REALLIM_RMUL THEN ASM_REWRITE_TAC[]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `((\n. (&1 - tr_schanuel_cube_batch_h (tr_schanuel_cube_batch_of n))
                         pow CARD(iota:I->bool) * (P - &1 / &2)) ---> P - &1 / &2)
                 sequentially` ASSUME_TAC THENL
    [(SUBGOAL_THEN `P - &1 / &2 = (&1 - &0) pow CARD(iota:I->bool) * (P - &1 / &2)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [REWRITE_TAC[REAL_SUB_RZERO; REAL_POW_ONE; REAL_MUL_LID]; ALL_TAC]) THEN
     ASM_SIMP_TAC[REALLIM_RMUL; REALLIM_POW; REALLIM_SUB; REALLIM_CONST];
     ALL_TAC]) THEN
  (MP_TAC(ISPECL [`sequentially`;
                  `\n. tr_schanuel_cube_frame_bill_bound (iota:I->bool) v
                    (tr_schanuel_cube_batch_h (tr_schanuel_cube_batch_of n) * K) * A`;
                  `&0`; `&1 / &4`] REALLIM_EVENTUALLY_UBOUND) THEN
   MP_TAC(ISPECL [`sequentially`;
                  `\n. (&1 - tr_schanuel_cube_batch_h (tr_schanuel_cube_batch_of n))
                         pow CARD(iota:I->bool) * (P - &1 / &2)`;
                  `P - &1 / &2`; `P - &3 / &4`] REALLIM_EVENTUALLY_LBOUND) THEN
   ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
   REWRITE_TAC[REAL_ARITH `P - &3 / &4 < P - &1 / &2`]) THEN
  (REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; EVENTUALLY_SEQUENTIALLY] THEN
   DISCH_THEN(X_CHOOSE_THEN `N0:num` (MP_TAC o SPEC `N0:num`)) THEN
   REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
   EXISTS_TAC `tr_schanuel_cube_batch_of N0` THEN
   ASM_SIMP_TAC[TR_SCHANUEL_CUBE_BATCH_OF; REAL_LT_IMP_LE]));;

let TR_SCHANUEL_CUBE_AMPLIFICATION_WINS = prove
 (`!(k:A ring) (iota:I->bool) H v TT Ls eta_r.
        tr_schanuel_cube_geodesic_geometry k (:real^2) (:real^2+real^2) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term)
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k (:num) (:num) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)
          (:((((I->num)+(I option))+(I->num))tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term) (:(idx)tr_schanuel_cube_geodesic_term) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+I) /\
        tr_schanuel_cube_geodesic_geometry k
          (:(idx)tr_schanuel_cube_geodesic_term->bool)
          (:((idx)tr_schanuel_cube_geodesic_term->bool)+(((I->num)+(I option))+(I->num))) /\
        tr_schanuel_cube_challenge k iota H v TT Ls eta_r
        ==> tr_schanuel_cube_challenge_won (:(I->num)+(I option)) (:I->num) (:I->num)
              k iota H v TT Ls`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [tr_schanuel_cube_challenge]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_FIELD_LEMMA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_SCHANUEL_CUBE_AMPLIFICATION_PREP) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[tr_schanuel_cube_challenge_won] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_cube_boundary (iota:I->bool) r`;
    `tr_schanuel_cube_ref_pos (iota:I->bool) r v`;
    `{p | tr_schanuel_cube_challenge_near (k:A ring) (iota:I->bool)
            (H:(real^2)layout#(idx->A)->real) v Ls eta_r r p}`;
    `tr_schanuel_cube_baseline (k:A ring) (iota:I->bool) r
       (tr_schanuel_cube_challenge_ref k iota r (H:(real^2)layout#(idx->A)->real) v)`;
    `tr_schanuel_cube_budget (iota:I->bool) r`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_CUBE_CHALLENGE_OUTLINE];
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN
  MP_TAC(SPEC `t:num` TR_SCHANUEL_CUBE_BATCH_EXISTS_GE) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_cube_n r b`; `tr_schanuel_cube_j (iota:I->bool) r b`;
    `tr_schanuel_cube_tile (iota:I->bool) r b`; `tr_schanuel_cube_hidden (iota:I->bool) r b`;
    `tr_schanuel_cube_place:(I->num)->I->(I->num)`;
    `tr_schanuel_cube_scaffold (k:A ring) (iota:I->bool) r b`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_CUBE_DEVICE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_CUBE_N_LE_N];
    ASM_SIMP_TAC[TR_SCHANUEL_CUBE_AMPLIFICATION_GOOD]]);;
