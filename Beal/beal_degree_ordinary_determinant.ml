(* ========================================================================= *)
(* Isometries are nonexpanding (BEAL_DEG_CLOSE_MUL), the approximate         *)
(* symmetry of a scene under the mixers (beal_deg_scene_symmetry) and the    *)
(* exact symmetry of the set of blocks of the data near the scene that it    *)
(* induces (BEAL_DEG_SCENE_SYMMETRY_ACT: the hypothesis of the determinant   *)
(* inequality BEAL_DEG_STAGE_DET), the uniform-composition expected gain     *)
(* (beal_deg_mean, BEAL_DEG_EXPECT_GAIN), the determinant of the diagonal    *)
(* matrices of the gains (BEAL_DEG_SCENE_LCD_MAT) and the ordinary           *)
(* determinant estimate BEAL_DEG_SCENE_GOOD_GAIN: for a good block, the      *)
(* order of the raw body minus e plus the sum over the lines of the mean     *)
(* gains minus the losses is at most the order of the body of legs M that    *)
(* carry the loads, plus the error budget.                                   *)
(*                                                                           *)
(*   beal_deg_scene_symmetry L X u C q S   the approximate symmetry of the   *)
(*                                         scene C under the mixers          *)
(*   beal_deg_mean u d n g                 the expected gain                 *)
(*   beal_deg_scene_loss u n d a t w       the loss                          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_degree_block.ml and Beal/beal_degree_gain.ml; *)
(* matrices and mixers as in Beal/beal_degree_span.ml).                      *)
(* - BEAL_DEG_CLOSE_MUL: the field with its absolute value is k:A ring with  *)
(*   field k and nonarchimedean_absolute_value k v; an invertible matrix is  *)
(*   G in group_carrier (rmatrix_general_linear_group k {j | j < n}); the    *)
(*   vectors are x, y:num->A typed for r < n; the product of the matrix and  *)
(*   x is rmatrix_apply k {j | j < n} {j | j < n} G x.                       *)
(* - A subring is S:A->bool with S subring_of beal_cone_pm_ring L in the     *)
(*   statements; that it lies in the integers is                             *)
(*   S SUBSET beal_cone_pm_int L; the mixers are the                         *)
(*   G IN beal_deg_mixers (beal_cone_pm_ring L) (beal_cone_pm_av L) n u S,   *)
(*   with the matrices G i.                                                  *)
(* - A permutation of the assignments is e with                              *)
(*   BIJ e (ixpow X n) (ixpow X n); the order of bodies is SUBSET; the data  *)
(*   of the scene are the vectors beal_deg_scene_data C n x i : num->A.      *)
(* - BEAL_DEG_SCENE_SYMMETRY_ACT: data near the scene are w' with            *)
(*   beal_deg_data L X u n w' /\ beal_deg_scene_near L X u n C q w'; the     *)
(*   equation of vectors is stated at the keys m (lines are not              *)
(*   normalized); the tuple of the representations is the function           *)
(*   \j. beal_deg_rep (beal_cone_pm_ring L) n u (d j) G, for all j.          *)
(* - beal_deg_mean: the expectation over the keys is the sum over            *)
(*   beal_deg_keys n u d divided by its cardinal (as beal_wc_expect); the    *)
(*   part 0 of a key m is the function beal_deg_parts n u m 0 : I->num. The  *)
(*   logarithm of the absolute value of p is log (the argument is positive   *)
(*   in characteristic 0), as in BEAL_DEG_REP_SPAN.                          *)
(* - That beal_deg_net u s g j is monotone is monotonicity for the order of  *)
(*   the values on u (Beal/beal_degree_gain.ml).                             *)
(* - BEAL_DEG_EXPECT_GAIN and BEAL_DEG_SCENE_LCD_MAT have the hypothesis     *)
(*   that g (resp. g j) depends on its argument k:I->num through the values  *)
(*   on u only: the functions beal_deg_parts n u m r are not normalized      *)
(*   outside u (the junk value of ixapp there depends on m), so the          *)
(*   statements are false without it. In BEAL_DEG_SCENE_GOOD_GAIN it follows *)
(*   from the monotonicity hypothesis.                                       *)
(* - BEAL_DEG_SCENE_LCD_MAT: beal_deg_scene_mat is the tuple over J          *)
(*   (Beal/beal_degree_gain.ml); the statement is at j IN J and has          *)
(*   ~(n = 0); in BEAL_DEG_EXPECT_GAIN that follows from r < n.              *)
(* - BEAL_DEG_SCENE_SYMMETRY_ACT, BEAL_DEG_SCENE_GOOD_GAIN: the typing of S, *)
(*   w, M stands as hypotheses; characteristic zero is                       *)
(*   ring_char (beal_cone_pm_ring L) = 0.                                    *)
(* Inputs: Beal/beal_degree_gain.ml (beal_deg_scene_near, beal_deg_load,     *)
(* beal_deg_net, beal_deg_scene_mat, beal_deg_scene_budget,                  *)
(* BEAL_DEG_SCENE_NEAR_VAL_BOUND; through it Beal/beal_degree_block.ml and   *)
(* BEAL_DEG_STAGE_DET), Beal/beal_degree_span.ml (beal_deg_mixers,           *)
(* BEAL_DEG_REP_ISO, BEAL_DEG_REP_SPAN), and Beal/beal_cone.ml (the cost     *)
(* laws).                                                                    *)
(* Proofs. BEAL_DEG_SCENE_GOOD_GAIN: from BEAL_DEG_STAGE_DET at              *)
(* X := ixpow X n, D := \j. beal_deg_keys n u (d j), S :=                    *)
(* beal_deg_scene_stage L X C n, ws := {w | beal_deg_data L X u n w /\       *)
(* beal_deg_scene_near L X u n C q w}, f := \w. beal_deg_block L n u s d w,  *)
(* gs := the mixers, U := \G. RESTRICTION J (\j. beal_deg_rep .. (d j) G)    *)
(* (in the carrier by BEAL_DEG_REP and BEAL_DEG_GLT_CARRIER; isometries by   *)
(* BEAL_DEG_REP_ISO at O := beal_cone_pm_int L; the symmetry by              *)
(* BEAL_DEG_SCENE_SYMMETRY_ACT, where beal_deg_lines_act reads the tuple at  *)
(* j IN J only; the span test by BEAL_DEG_REP_SPAN), A := beal_deg_scene_mat *)
(* L u J g n d (BEAL_DEG_SCENE_MAT), w0 := beal_deg_scene_data C n,          *)
(* r := &n * (ord - e) (the definition of beal_deg_scene_good),              *)
(* t := &n * (ord + budget) (BEAL_DEG_SCENE_NEAR_VAL_BOUND); then            *)
(* BEAL_DEG_SCENE_LCD_MAT (the dependence of g j on k on u only follows from *)
(* the monotonicity of beal_deg_net) and division by &n.                     *)
(* BEAL_DEG_CLOSE_MUL: from BEAL_DEG_AV_SUM_LE. BEAL_DEG_SCENE_LCD_MAT: from *)
(* BEAL_DEG_EXPECT_GAIN (BEAL_DEG_LCD_DIA, BEAL_DEG_SP_PROD).                *)
(* BEAL_DEG_SCENE_SYMMETRY_ACT: the data w' x i is the product of the matrix *)
(* G i and the vector w (e' x) i, for an inverse e' of e on the assignments  *)
(* (BIJECTIVE_ON_LEFT_RIGHT_INVERSE); nearness by BEAL_DEG_CLOSE_MUL and the *)
(* ultrametric inequality; the simulation by BEAL_CONE_BODY_GEN_LE_IFF from  *)
(* BEAL_DEG_SCENE_STAGE_GEN and BEAL_CONE_BODY_GEN_COMAP; the equation by    *)
(* BEAL_DEG_BLOCK_EQ and BEAL_DEG_REP_ACTION (the product with the matrix    *)
(* reads the block on the keys only, where it is beal_deg_block_mon).        *)
(* BEAL_DEG_EXPECT_GAIN: the involution of the keys that exchanges the parts *)
(* 0 and r of every component (BEAL_DEG_EXPECT_SWAP) and                     *)
(* SUM_EQ_GENERAL_INVERSES; the hypothesis that g reads its argument on u    *)
(* only is used for the junk values of the parts outside u.                  *)
(* Lemmas: BEAL_DEG_SYMMETRY_APPLY_CONGR, BEAL_DEG_SYMMETRY_APPLY_SMUL,      *)
(* BEAL_DEG_SYMMETRY_BLOCK_MON_CONGR, BEAL_DEG_SYMMETRY_SUB_SPLIT,           *)
(* BEAL_DEG_EXPECT_SWAP.                                                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_gain.ml";;
needs "Beal/beal_degree_span.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Symmetry.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Isometries are nonexpanding                                               *)
let BEAL_DEG_CLOSE_MUL = prove
 (`!(k:A ring) v (n:num) G x y t (r:num).
        field k /\ nonarchimedean_absolute_value k v /\
        G IN group_carrier (rmatrix_general_linear_group k {j:num | j < n}) /\
        beal_deg_iso k v {j:num | j < n} G /\
        (!r. r < n ==> x r IN ring_carrier k /\ y r IN ring_carrier k) /\
        &0 <= t /\ (!r. r < n ==> v (ring_sub k (x r) (y r)) <= t) /\ r < n
        ==> v (ring_sub k
                 (rmatrix_apply k {j:num | j < n} {j:num | j < n} G x r)
                 (rmatrix_apply k {j:num | j < n} {j:num | j < n} G y r)) <= t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) v` ASSUME_TAC THENL
   [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n ==> (G:num->num->A) i j IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_ENTRY; IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; GSYM RING_SUM_SUB; FINITE_NUMSEG_LT;
    RING_MUL] THEN
  MATCH_MP_TAC BEAL_DEG_AV_SUM_LE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; GSYM RING_SUB_LDISTRIB; ABSOLUTE_VALUE_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `&1 * (t:real)` THEN
  ASM_SMT_TAC[REAL_LE_MUL2; beal_deg_iso; beal_deg_size; ABSOLUTE_VALUE_POS; RING_SUB]);;

(* The symmetry of a scene: any mixer induces an approximate symmetry on     *)
(* assignments                                                               *)
let beal_deg_scene_symmetry = new_definition
 `beal_deg_scene_symmetry (L:beal_pm) (X:idx->bool) (u:I->bool)
                          (C:beal_scene) (q:real) (S:A->bool) <=>
    !(n:num) G.
        G IN beal_deg_mixers (beal_cone_pm_ring L) (beal_cone_pm_av L) n u S
        ==> ?e. BIJ e (ixpow X n) (ixpow X n) /\
                beal_deg_copies L X (beal_deg_scene_base L X C) n SUBSET
                beal_cone_body_comap L (ixpow X n) (ixpow X n)
                  (beal_deg_copies L X (beal_deg_scene_base L X C) n) e /\
                !x i (r:num).
                    x IN ixpow X n /\ i IN u /\ r < n
                    ==> beal_cone_pm_av L
                          (ring_sub (beal_cone_pm_ring L)
                             (rmatrix_apply (beal_cone_pm_ring L)
                                {j:num | j < n} {j:num | j < n} (G i)
                                (beal_deg_scene_data C n x i) r)
                             (beal_deg_scene_data C n (e x) i r)) <=
                        exp(--q)`;;

(* Lemmas for BEAL_DEG_SCENE_SYMMETRY_ACT: the product of a matrix and a     *)
(* vector reads the vector on the index set only and commutes with scalars;  *)
(* beal_deg_block_mon depends on the vectors on u and r < n only; a          *)
(* difference split in two                                                   *)
let BEAL_DEG_SYMMETRY_APPLY_CONGR = prove
 (`!(r:A ring) (s:B->bool) (t:C->bool) a v v' i.
        i IN s /\ (!l. l IN t ==> v l = v' l)
        ==> rmatrix_apply r s t a v i = rmatrix_apply r s t a v' i`,
  ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; RING_SUM_EQ]);;

let BEAL_DEG_SYMMETRY_APPLY_SMUL = prove
 (`!(r:A ring) (n:num) G c v (i:num).
        c IN ring_carrier r /\
        (!a b. a < n /\ b < n ==> G a b IN ring_carrier r) /\
        (!b. b < n ==> v b IN ring_carrier r) /\ i < n
        ==> rmatrix_apply r {j:num | j < n} {j:num | j < n} G
              (\b. ring_mul r c (v b)) i =
            ring_mul r c
              (rmatrix_apply r {j:num | j < n} {j:num | j < n} G v i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT;
    RING_MUL] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_AC]);;

let BEAL_DEG_SYMMETRY_BLOCK_MON_CONGR = prove
 (`!(k:A ring) (n:num) (u:I->bool) d x y.
        (!i (r:num). i IN u /\ r < n ==> x i r = y i r)
        ==> beal_deg_block_mon k n u d x = beal_deg_block_mon k n u d y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_block_mon] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ]);;

let BEAL_DEG_SYMMETRY_SUB_SPLIT = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r a c = ring_add r (ring_sub r a b) (ring_sub r b c)`,
  RING_TAC);;

let BEAL_DEG_SCENE_SYMMETRY_ACT = prove
 (`!(L:beal_pm) X (u:I->bool) (C:beal_scene) q S (n:num) w (s:I->M->real) d G.
        beal_cone_price_model L /\ FINITE X /\ FINITE u /\
        beal_deg_scene L X u C /\ S subring_of beal_cone_pm_ring L /\
        beal_deg_data L X u n w /\
        beal_deg_scene_symmetry L X u C q S /\
        beal_deg_scene_near L X u n C q w /\
        G IN beal_deg_mixers (beal_cone_pm_ring L) (beal_cone_pm_av L) n u S
        ==> ?w' e. beal_deg_data L X u n w' /\
                   beal_deg_scene_near L X u n C q w' /\
                   BIJ e (ixpow X n) (ixpow X n) /\
                   beal_cone_fam_sim (beal_cone_pm_ring L) (beal_cone_pm_int L)
                     (ixpow X n)
                     (beal_cone_fam_comap
                        (beal_deg_stage_c (beal_deg_scene_stage L X C n)) e)
                     (beal_deg_stage_c (beal_deg_scene_stage L X C n)) /\
                   !j x m. x IN ixpow X n /\ m IN beal_deg_keys n u (d j)
                           ==> beal_deg_lines_act L
                                 (\j. beal_deg_keys n u (d j))
                                 (beal_deg_block L n u s d w)
                                 (\j. beal_deg_rep (beal_cone_pm_ring L) n u
                                        (d j) G) j x m =
                               beal_deg_block L n u s d w' j (e x) m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  SUBGOAL_THEN
   `!i:I. i IN u
          ==> (G:I->num->num->A) i IN
              group_carrier (rmatrix_general_linear_group (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n}) /\
              beal_deg_iso (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_av (L:beal_pm)) {r:num | r
                  < n} (G i) /\
              G i IN rmatrix (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n} /\
              (!a b. a < n /\ b < n ==> G i a b IN ring_carrier (beal_cone_pm_ring (L:beal_pm)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(G:I->num->num->A) IN beal_deg_mixers (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_av
         (L:beal_pm)) n (u:I->bool) S` THEN
    REWRITE_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes] THEN
    ASM_SMT_TAC[IN_RMATRIX_GENERAL_LINEAR_GROUP; FINITE_NUMSEG_LT; RMATRIX_ENTRY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `G:I->num->num->A`] o
    GEN_REWRITE_RULE I [beal_deg_scene_symmetry]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?e':idx->idx. (!y. y IN (ixpow (X:idx->bool) n) ==> e' y IN (ixpow (X:idx->bool) n)) /\
                  (!y. y IN (ixpow (X:idx->bool) n) ==> e (e' y) = y) /\
                  (!x. x IN (ixpow (X:idx->bool) n) ==> e' (e x) = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (ixpow (X:idx->bool) n) ==> (e:idx->idx) x IN (ixpow (X:idx->bool) n)`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\(x:idx) (i:I). rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n}
       ((G:I->num->num->A) i)
                       ((w:idx->I->num->A) ((e':idx->idx) x) i)`;
    `e:idx->idx`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(x:idx) (i:I) (v:num->A) (r:num).
        r < n
        ==> rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n}
            ((G:I->num->num->A) i) v r IN
            ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [SIMP_TAC[RMATRIX_APPLY_COMPONENT; IN_ELIM_THM; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:idx) (i:I) (r:num).
        x IN (ixpow (X:idx->bool) n) /\ i IN u /\ r < n
        ==> beal_deg_scene_z (C:beal_scene) i (ixapp {r:num | r < n} x r) IN
            ring_carrier (beal_cone_pm_ring (L:beal_pm))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_SCENE_INT; TR_TENSOR_PRICE_POWER_IXPOW_APP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_deg_data (L:beal_pm) X (u:I->bool) n
      (\x i. rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n}
          ((G:I->num->num->A) i)
               ((w:idx->I->num->A) ((e':idx->idx) x) i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_deg_data]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_deg_scene_near] THEN
    MAP_EVERY X_GEN_TAC [`y:idx`; `i:I`; `r:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(beal_cone_pm_ring (L:beal_pm))`;
      `rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n} ((G:I->num->num->A) i)
         ((w:idx->I->num->A) ((e':idx->idx) y) i) r`;
      `rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n} ((G:I->num->num->A) i)
         (beal_deg_scene_data (C:beal_scene) n ((e':idx->idx) y) i) r`;
      `beal_deg_scene_z (C:beal_scene) (i:I) (ixapp {r:num | r < n} y r):A`]
     BEAL_DEG_SYMMETRY_SUB_SPLIT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE o
      lhand o snd) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= t /\ b <= t ==> x <= max a b ==> x <= t`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_DEG_CLOSE_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE] THEN
      REWRITE_TAC[beal_deg_scene_data] THEN ASM_SMT_TAC[beal_deg_data; beal_deg_scene_near];
      ASM_SMT_TAC[beal_deg_scene_data]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_SCENE_STAGE_GEN; BEAL_CONE_BODY_GEN_COMAP; BEAL_DEG_COPIES;
     BEAL_DEG_SCENE_BASE; BEAL_CONE_BODY_GEN_LE_IFF];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_deg_lines_act] THEN
  MP_TAC(ISPECL
   [`(beal_cone_pm_ring (L:beal_pm))`; `beal_deg_keys n (u:I->bool) ((d:M->I->num) j)`;
    `beal_deg_keys n (u:I->bool) ((d:M->I->num) j)`;
    `beal_deg_rep (beal_cone_pm_ring (L:beal_pm)) n (u:I->bool) ((d:M->I->num) j) G`;
    `beal_deg_block (L:beal_pm) n (u:I->bool) (s:I->M->real) d w j x`;
    `beal_deg_block_mon (beal_cone_pm_ring (L:beal_pm)) n (u:I->bool) ((d:M->I->num) j)
       (\i r. ring_mul (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_scl L ((s:I->M->real) i j))
                          ((w:idx->I->num->A) x i r))`;
    `m:idx`] BEAL_DEG_SYMMETRY_APPLY_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_DEG_BLOCK_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_DEG_REP_ACTION o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; BEAL_CONE_PM_SCL; beal_deg_data];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `u:I->bool`; `n:num`; `s:I->M->real`;
    `d:M->I->num`;
    `\(x:idx) (i:I). rmatrix_apply (beal_cone_pm_ring (L:beal_pm)) {r:num | r < n} {r:num | r < n}
        ((G:I->num->num->A) i)
                       ((w:idx->I->num->A) ((e':idx->idx) x) i)`;
    `j:M`; `(e:idx->idx) x`; `m:idx`] BEAL_DEG_BLOCK_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN MATCH_MP_TAC BEAL_DEG_SYMMETRY_BLOCK_MON_CONGR THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_DEG_SYMMETRY_APPLY_SMUL THEN
  ASM_SMT_TAC[BEAL_CONE_PM_SCL; beal_deg_data]);;

(* ------------------------------------------------------------------------- *)
(* The expected gain and the determinant estimate.                           *)
(* ------------------------------------------------------------------------- *)

(* The uniform-composition expected gain                                     *)
let beal_deg_mean = new_definition
 `beal_deg_mean (u:I->bool) (d:I->num) (n:num) (g:(I->num)->real) =
    sum (beal_deg_keys n u d) (\m. g (beal_deg_parts n u m 0)) /
    &(CARD (beal_deg_keys n u d))`;;

(* The exchange of the parts 0 and r of a weak composition (for the proof of *)
(* BEAL_DEG_EXPECT_GAIN): it is a weak composition of the same degree, its   *)
(* values, and it is an involution                                           *)
let BEAL_DEG_EXPECT_SWAP = prove
 (`!(n:num) d (r:num) k.
        r < n /\ k IN beal_wc n d
        ==> beal_wc_mk n
              (\j. beal_wc_val n k
                     (if j = 0 then r else if j = r then 0 else j)) IN
            beal_wc n d /\
            (!j. j < n
                 ==> beal_wc_val n
                       (beal_wc_mk n
                          (\j. beal_wc_val n k
                                 (if j = 0 then r else if j = r then 0 else j)))
                       j =
                     beal_wc_val n k
                       (if j = 0 then r else if j = r then 0 else j)) /\
            beal_wc_mk n
              (\j. beal_wc_val n
                     (beal_wc_mk n
                        (\j. beal_wc_val n k
                               (if j = 0 then r else if j = r then 0 else j)))
                     (if j = 0 then r else if j = r then 0 else j)) = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:num. j < n
            ==> (if j = 0 then r else if j = r then 0 else j) < n /\
                (if (if j = 0 then r else if j = r then 0 else j) = 0 then r
                 else if (if j = 0 then r else if j = r then 0 else j) = r
                      then 0
                 else (if j = 0 then r else if j = r then 0 else j)) = j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [SIMP_TAC[BEAL_WC_VAL_MK]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WC_MK_IN THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM(MATCH_MP BEAL_WC_SUM th)]) THEN
    MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC
     [`\j:num. if j = 0 then r else if j = r then 0 else j`;
      `\j:num. if j = 0 then r else if j = r then 0 else j`] THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM(MATCH_MP BEAL_WC_MK_VAL th)]) THEN
    SUBGOAL_THEN
     `!f g. (!j:num. j < n ==> f j = g j) ==> beal_wc_mk n f = beal_wc_mk n g`
    MATCH_MP_TAC THENL
     [ASM_SIMP_TAC[beal_wc_mk; TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM];
      ASM_SIMP_TAC[]]]);;

let BEAL_DEG_EXPECT_GAIN = prove
 (`!(u:I->bool) d (n:num) g (r:num).
        FINITE u /\ r < n /\
        (!k k'. (!i. i IN u ==> k i = k' i) ==> g k = g k')
        ==> sum (beal_deg_keys n u d) (\m. g (beal_deg_parts n u m r)) /
            &(CARD (beal_deg_keys n u d)) =
            beal_deg_mean u d n g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_mean] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC
   `ph = \m:idx. ixfun (u:I->bool)
           (\i. beal_wc_mk n
                  (\j. beal_wc_val n (ixapp u m i)
                         (if j = 0 then r else if j = r then 0 else j)))` THEN
  SUBGOAL_THEN
   `!m. m IN beal_deg_keys n (u:I->bool) d
        ==> (ph:idx->idx) m IN beal_deg_keys n u d /\
            (!i. i IN u
                 ==> ixapp u (ph m) i =
                     beal_wc_mk n
                       (\j. beal_wc_val n (ixapp u m i)
                              (if j = 0 then r else if j = r then 0 else j)) /\
                     ixapp u m i IN beal_wc n (d i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i:I. i IN u ==> ixapp u m i IN beal_wc n (d i)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; beal_deg_keys];
      ALL_TAC] THEN
    EXPAND_TAC "ph" THEN ASM_SIMP_TAC[beal_deg_keys; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXAPP_IXFUN] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_DEG_EXPECT_SWAP];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`ph:idx->idx`; `ph:idx->idx`] THEN
  SUBGOAL_THEN
   `!m. m IN beal_deg_keys n (u:I->bool) d ==> (ph:idx->idx) (ph m) = m`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:I->bool`; `\i:I. beal_wc n (d i)`; `\i:I. beal_wc n (d i)`;
      `(ph:idx->idx) (ph (m:idx))`; `m:idx`] TR_BASIC_IXPI_EXT) THEN
    ASM_SIMP_TAC[GSYM beal_deg_keys] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`n:num`; `(d:I->num) i`; `r:num`; `ixapp (u:I->bool) m i`]
      BEAL_DEG_EXPECT_SWAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `m:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    not(free_in `ph:idx->idx` (concl th)) && is_forall(concl th) &&
    free_in `g:(I->num)->real` (concl th))) THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[beal_deg_parts] THEN
  MP_TAC(ISPECL [`n:num`; `(d:I->num) i`; `r:num`; `ixapp (u:I->bool) m i`]
    BEAL_DEG_EXPECT_SWAP) THEN
  ASM_SMT_TAC[]);;

let BEAL_DEG_SCENE_LCD_MAT = prove
 (`!(L:beal_pm) (u:I->bool) (J:M->bool) (n:num) d g j.
        beal_cone_price_model L /\ FINITE u /\ ~(n = 0) /\ j IN J /\
        (!k k'. (!i. i IN u ==> k i = k' i) ==> g j k = g j k')
        ==> beal_deg_lcd (beal_cone_pm_ring L) (beal_cone_pm_av L)
              (beal_deg_keys n u (d j)) (beal_deg_scene_mat L u J g n d j) /
            &(CARD (beal_deg_keys n u (d j))) =
            &n * beal_deg_mean u (d j) n (g j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  SUBGOAL_THEN
   `~(&(CARD (beal_deg_keys n (u:I->bool) ((d:M->I->num) j))) = &0)`
  (LABEL_TAC "card") THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; BEAL_DEG_KEYS_FINITE; BEAL_DEG_KEYS_NONEMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_deg_scene_mat; beal_deg_dias; RESTRICTION; BEAL_DEG_LCD_DIA;
    BEAL_DEG_KEYS_FINITE; BEAL_DEG_SCENE_FACTOR] THEN
  SUBGOAL_THEN
   `!m:idx. beal_deg_sp (beal_cone_pm_av (L:beal_pm))
              (beal_deg_scene_factor L n (g:M->(I->num)->real) j
                 (beal_deg_parts n (u:I->bool) m)) =
            sum {r:num | r < n} (\r. g j (beal_deg_parts n u m r))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[beal_deg_scene_factor] THEN
    MP_TAC(ISPECL
     [`beal_cone_pm_ring (L:beal_pm)`; `beal_cone_pm_av (L:beal_pm)`;
      `{r:num | r < n}`;
      `\r:num. beal_cone_pm_scl (L:beal_pm)
                 (--((g:M->(I->num)->real) j (beal_deg_parts n (u:I->bool) m r)))`]
     BEAL_DEG_SP_PROD) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[FIELD_UNIT; BEAL_CONE_PM_SCL;
      BEAL_CONE_PM_SCL_NE_ZERO; SUM_EQ; beal_deg_sp; BEAL_CONE_PM_AV_SCL; LOG_EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(m:idx) (r:num). (g:M->(I->num)->real) j (beal_deg_parts n (u:I->bool) m r)`;
    `beal_deg_keys n (u:I->bool) ((d:M->I->num) j)`; `{r:num | r < n}`]
   SUM_SWAP) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_DEG_KEYS_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum {r:num | r < n}
        (\r. sum (beal_deg_keys n (u:I->bool) ((d:M->I->num) j))
                 (\m. (g:M->(I->num)->real) j (beal_deg_parts n u m r))) =
    sum {r:num | r < n}
        (\r. &(CARD (beal_deg_keys n u (d j))) *
             beal_deg_mean u (d j) n (g j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `r:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`u:I->bool`; `(d:M->I->num) j`; `n:num`; `(g:M->(I->num)->real) j`;
      `r:num`] BEAL_DEG_EXPECT_GAIN) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "card" MP_TAC THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  USE_THEN "card" MP_TAC THEN CONV_TAC REAL_FIELD);;

let beal_deg_scene_loss = new_definition
 `beal_deg_scene_loss (u:I->bool) (n:num) (d:I->num) (a:real) (t:real)
                      (w:real) =
    sum u (\i. &6 * a * &(d i) - (&n * t + &(d i) / t) * w) / &n`;;

let BEAL_DEG_SCENE_GOOD_GAIN = prove
 (`!(L:beal_pm) X (u:I->bool) (J:M->bool) (C:beal_scene) s (n:num) d q e a t
    S (p:num) M g.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE u /\ FINITE J /\ beal_deg_scene L X u C /\
        ring_char (beal_cone_pm_ring L) = 0 /\ ~(n = 0) /\
        beal_deg_scene_good L X u J C s e n d /\ &0 < q /\
        S subring_of beal_cone_pm_ring L /\ S SUBSET beal_cone_pm_int L /\
        beal_deg_scene_symmetry L X u C q S /\
        &0 < a /\ (?x. x IN S /\ beal_cone_pm_av L x = exp(--a)) /\
        prime p /\
        beal_cone_pm_av L (ring_of_num (beal_cone_pm_ring L) p) < &1 /\
        &0 < t /\
        (!j. j IN J ==> beal_cone_leg L X (M j)) /\
        (!j. j IN J
             ==> beal_deg_load L u (M j) (beal_deg_scene_z C)
                               (beal_deg_net u s g j)) /\
        (!j k k'. j IN J /\ (!i. i IN u ==> k i <= k' i)
                  ==> beal_deg_net u s g j k <= beal_deg_net u s g j k')
        ==> beal_cone_body_ord L X
              (beal_deg_scene_body L X J C (beal_deg_scene_raw L X u C s)) -
            e +
            sum J (\j. beal_deg_mean u (d j) n (g j) -
                       beal_deg_scene_loss u n (d j) a t
                         (log (beal_cone_pm_av L
                                 (ring_of_num (beal_cone_pm_ring L) p)))) <=
            beal_cone_body_ord L X (beal_deg_scene_body L X J C M) +
            beal_deg_scene_budget u J (beal_deg_scene_d C)
                                  (beal_deg_scene_h C) q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_DEG_TENSOR_FLEX) THEN
  SUBGOAL_THEN
   `!G. G IN beal_deg_mixers (beal_cone_pm_ring (L:beal_pm))
                             (beal_cone_pm_av L) n (u:I->bool) S
        ==> !i. i IN u
                ==> G i IN group_carrier
                      (rmatrix_general_linear_group (beal_cone_pm_ring L)
                                                    {j:num | j < n}) /\
                    beal_deg_iso (beal_cone_pm_ring L) (beal_cone_pm_av L)
                                 {j:num | j < n} (G i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_DEG_IN_MIXERS; beal_deg_mixes];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN (J:M->bool)
        ==> (!k k'. (!i. i IN (u:I->bool) ==> k i = k' i)
                    ==> (g:M->(I->num)->real) j k = g j k')`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:M` THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`j:M`; `k:I->num`; `k':I->num`] th) THEN
      MP_TAC(SPECL [`j:M`; `k':I->num`; `k:I->num`] th)) THEN
    ASM_SIMP_TAC[LE_REFL; beal_deg_net] THEN
    ASM_SMT_TAC[SUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `ixpow (X:idx->bool) n`; `J:M->bool`;
    `\j:M. beal_deg_keys n (u:I->bool) ((d:M->I->num) j)`;
    `beal_deg_scene_stage (L:beal_pm) X (C:beal_scene) n`;
    `{w:idx->I->num->A | beal_deg_data (L:beal_pm) X (u:I->bool) n w /\
                         beal_deg_scene_near L X u n (C:beal_scene) q w}`;
    `\w:idx->I->num->A. beal_deg_block (L:beal_pm) n (u:I->bool)
                           (s:I->M->real) (d:M->I->num) w`;
    `beal_deg_mixers (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_av L) n
                     (u:I->bool) S`;
    `\G:I->num->num->A.
        RESTRICTION (J:M->bool)
          (\j. beal_deg_rep (beal_cone_pm_ring (L:beal_pm)) n (u:I->bool)
                            ((d:M->I->num) j) G)`;
    `\j:M. sum (u:I->bool)
             (\i. &6 * a * &((d:M->I->num) j i) -
                  (&n * t + &(d j i) / t) *
                  log (beal_cone_pm_av (L:beal_pm)
                         (ring_of_num (beal_cone_pm_ring L) p)))`;
    `beal_deg_scene_mat (L:beal_pm) (u:I->bool) (J:M->bool) g n d`;
    `beal_deg_scene_data (C:beal_scene) n`;
    `&n * (beal_cone_body_ord (L:beal_pm) X
             (beal_deg_scene_body L X (J:M->bool) (C:beal_scene)
                (beal_deg_scene_raw L X (u:I->bool) C (s:I->M->real))) - e)`;
    `&n * (beal_cone_body_ord (L:beal_pm) X
             (beal_deg_scene_body L X (J:M->bool) (C:beal_scene) M) +
           beal_deg_scene_budget (u:I->bool) J (beal_deg_scene_d C)
                                 (beal_deg_scene_h C) q)`]
   BEAL_DEG_STAGE_DET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; BEAL_DEG_KEYS_FINITE;
                 BEAL_DEG_KEYS_NONEMPTY; BEAL_DEG_BLOCK; BEAL_DEG_SCENE_MAT;
                 BEAL_DEG_SCENE_STAGE] THEN
    REPEAT CONJ_TAC THENL
     [(* the representations of the mixers are in the group *)
      ASM_SMT_TAC[BEAL_DEG_GLT_CARRIER; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
        BEAL_DEG_REP];
      (* they are isometries *)
      MAP_EVERY X_GEN_TAC [`G:I->num->num->A`; `j:M`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC BEAL_DEG_REP_ISO THEN
      EXISTS_TAC `beal_cone_pm_int (L:beal_pm)` THEN
      ASM_SIMP_TAC[BEAL_CONE_PM_INT_SUBRING; beal_cone_pm_int; IN_ELIM_THM];
      (* the symmetry of the blocks of the data near the scene *)
      MAP_EVERY X_GEN_TAC [`w:idx->I->num->A`; `G:I->num->num->A`] THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL BEAL_DEG_SCENE_SYMMETRY_ACT) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w':idx->I->num->A` THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[beal_deg_lines_act; RESTRICTION];
      (* the span test *)
      X_GEN_TAC `j:M` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC BEAL_DEG_REP_SPAN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(S:A->bool) SUBSET beal_cone_pm_int (L:beal_pm)` THEN
        SIMP_TAC[SUBSET; beal_cone_pm_int; IN_ELIM_THM];
        EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
      (* the data of the scene are data near the scene *)
      MATCH_MP_TAC BEAL_DEG_SCENE_DATA THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[beal_deg_scene_near; beal_deg_scene_data] THEN
      ASM_SMT_TAC[BEAL_DEG_SCENE_INT; TR_TENSOR_PRICE_POWER_IXPOW_APP; RING_SUB_REFL;
        ABSOLUTE_VALUE_0; REAL_EXP_POS_LE];
      ASM_SMT_TAC[beal_deg_scene_good];
      ASM_SIMP_TAC[BEAL_DEG_SCENE_NEAR_VAL_BOUND]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (J:M->bool)
      (\j. beal_deg_lcd (beal_cone_pm_ring (L:beal_pm)) (beal_cone_pm_av L)
             (beal_deg_keys n (u:I->bool) ((d:M->I->num) j))
             (beal_deg_scene_mat L u J g n d j) /
           &(CARD (beal_deg_keys n u (d j))) -
           sum u (\i. &6 * a * &(d j i) -
                      (&n * t + &(d j i) / t) *
                      log (beal_cone_pm_av L
                             (ring_of_num (beal_cone_pm_ring L) p)))) =
    &n * sum J (\j. beal_deg_mean u (d j) n (g j) -
                    beal_deg_scene_loss u n (d j) a t
                      (log (beal_cone_pm_av L
                              (ring_of_num (beal_cone_pm_ring L) p))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL BEAL_DEG_SCENE_LCD_MAT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[beal_deg_scene_loss] THEN
    SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ADD_LDISTRIB; REAL_LE_LMUL_EQ]);;

type_invention_error := false;;
