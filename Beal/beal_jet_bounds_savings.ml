(* ========================================================================= *)
(* Linear combinations of two additive maps with coefficients (rows) and     *)
(* their pulls; blocks of the first two layers; THE TILE REQUEST of an input *)
(* at a place (the second-order jets at all branches of one shift, on a      *)
(* rectangle of height U, read on the linear rows hot . alpha +              *)
(* cold . beta), its clearing through the envelope, and the SAVINGS: the     *)
(* defect of the requests against a probe G that covers alpha up to A + w/2  *)
(* and beta up to A - w/2 is at most the net tile price beal_jets_remainder  *)
(* (BEAL_JETS_FRAME_SAVINGS); uniformly in the frame for every large U and   *)
(* ample budget (beal_jets_priced, BEAL_JETS_EVENTUALLY_PRICED).             *)
(*                                                                           *)
(*   beal_jets_coeff_row X C f g x y                                         *)
(*       the row: the linear combination of f and g with the coefficients    *)
(*       C x, C y; it is additive (BEAL_JETS_COEFF_ROW);                     *)
(*       BEAL_JETS_COEFF_ROW_APPLY, _ROW_LE, _ROW_STAR, _ROW_ADD, _ROW_MOD   *)
(*   BEAL_JETS_FRAME_KILL_FIRST, _CAP_BLOCKS, _TILT_BLOCK, _CEIL_BLOCK       *)
(*       the blocks of the first two layers                                  *)
(*   beal_jets_frame_requests L k P b tt Y al be si s v D m U                *)
(*       the tile request: requests on the linear rows of the slots; a       *)
(*       bounded probe on Y (BEAL_JETS_FRAME_REQUESTS)                       *)
(*   beal_jets_frame_common P tt al be m cl                                  *)
(*       the common argument; additive (BEAL_JETS_FRAME_COMMON);             *)
(*       BEAL_JETS_FRAME_CLEARED                                             *)
(*   beal_jets_frame_covers L tt Y si al G t                                 *)
(*       G supplies frame probes on al up to height t                        *)
(*   beal_jets_frame_extra L P b tt Y si m de be                             *)
(*       the extra first-layer request on be                                 *)
(*   beal_jets_frame_shorter L P b tt si m de                                *)
(*       two shorter profiles; BEAL_JETS_FRAME_SHORTER_PULL,                 *)
(*       BEAL_JETS_FRAME_SAVINGS                                             *)
(*   beal_jets_remainder k s v A U D                                         *)
(*       the net tile price: the price of the slot requests after flag taps, *)
(*       for one frequency band (BEAL_JETS_SUM_REMAINDER)                    *)
(*   beal_jets_priced (:A) (:I) k emb s v P b A U D m                        *)
(*       the condition for a budget, uniformly in the frame (unfolded, in    *)
(*       the form in which it is applied: BEAL_JETS_PRICED_DEFECT);          *)
(*       BEAL_JETS_EVENTUALLY_PRICED                                         *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_envelope.ml for the complex block, the     *)
(* frame block at the place and the envelope;                                *)
(* Beal/beal_jet_bounds_optimization.ml for designs and ample budgets).      *)
(* - The family Y of finite abelian groups is Y:I->(idx)group with           *)
(*   beal_pc_groups Y; additive maps f, g, alpha, beta are                   *)
(*   f, g, al, be:I->idx->idx with                                           *)
(*   group_homomorphism (Y i,ring_additive_group (X i)) at every i (X the    *)
(*   rings of the coefficient map resp. of the frame). The row               *)
(*   beal_jets_coeff_row X C f g x y at i and a is                           *)
(*   ring_add (X i) (ring_mul (X i) (C x i) (f i a))                         *)
(*                  (ring_mul (X i) (C y i) (g i a)); a pull along a row is  *)
(*   beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q (row), a  *)
(*   probe on Y.                                                             *)
(* - beal_jets_coeff_row and its five statements are for an arbitrary        *)
(*   coefficient map (generic field, the hypotheses of                       *)
(*   Beal/beal_jet_bounds_coefficients.ml); BEAL_JETS_FRAME_KILL_FIRST,      *)
(*   _CAP_BLOCKS, _TILT_BLOCK, _CEIL_BLOCK for an arbitrary frame with the   *)
(*   frame block of Beal/beal_jet_bounds_curved.ml (they do not use the      *)
(*   place v). Differences and divisibility in the ring of the prism are     *)
(*   ring_sub and ring_divides.                                              *)
(* - From beal_jets_frame_requests on the file is at the type complex with   *)
(*   the place datum of the input (\x. x, emb v): the branch of m and ta is  *)
(*   beal_jets_branch k (\x. x) m ta; hot, cold, the clearing cl and the     *)
(*   design de are those of Beal/beal_jet_bounds_clear.ml and                *)
(*   Beal/beal_jet_bounds_optimization.ml; a design is de with               *)
(*   beal_jets_design (tr_arith_fin_place_res_prime k v) b D m               *)
(*   (beal_spectral_input_flag s v) A U (beal_jets_clearing_big_z cl) H B    *)
(*   de. beal_jets_frame_extra and beal_jets_frame_shorter take the shift m  *)
(*   as an argument, and beal_jets_frame_requests the place v (hot and cold  *)
(*   need it).                                                               *)
(* - beal_jets_frame_covers quantifies over the bounded probes Q of the      *)
(*   frame at the sector of G: the sector si and the family Y are arguments. *)
(* - The defect and the cap of a probe are beal_pc_b_probe_defect,           *)
(*   beal_pc_b_probe_cap (real numbers); the degree of the number field is   *)
(*   extension_degree (subfield_generated k {},k) I; the logarithm of the    *)
(*   absolute value of the discriminant at v is                              *)
(*   lib_rlog (tr_arith_fin_place_abv k v                                    *)
(*               (ring_of_int k (number_field_discriminant k))).             *)
(* - beal_jets_priced quantifies over all series, frames, sectors and        *)
(*   families Y at the types A, I, which are phantom arguments (:A) (:I)     *)
(*   (as in beal_jets_available); the predicate contains the typing of what  *)
(*   it quantifies over (the series, the frame, Y, alpha, beta, G), not the  *)
(*   validity of its parameters. BEAL_JETS_EVENTUALLY_PRICED is for every    *)
(*   pair of types.                                                          *)
(* - For every large U and ample budget: eventually along at_posinfinity and *)
(*   beal_jets_ample.                                                        *)
(* - Typing is explicit, as described; in BEAL_JETS_FRAME_TILT_BLOCK that x  *)
(*   is in the ring (it is, as a Teichmuller element) is not asked           *)
(*   separately.                                                             *)
(* - BEAL_JETS_SUM_REMAINDER has number_field k and the place (for the       *)
(*   prime).                                                                 *)
(* Inputs: Beal/beal_jet_bounds_envelope.ml (the envelope,                   *)
(* BEAL_JETS_CLEARING_CONTAINS, BEAL_JETS_CLEARING_DISCOUNT; through it      *)
(* clearings, joints, the bridge), Beal/beal_jet_bounds_optimization.ml      *)
(* (beal_jets_design, beal_jets_ample, BEAL_JETS_DESIGN_EVENTUALLY).         *)
(* Proofs. BEAL_JETS_FRAME_CLEARED, _SHORTER_PULL and _SAVINGS are proved    *)
(* for an arbitrary frame first (BEAL_JB_SAVINGS_CLEARED_BRANCH,             *)
(* _SHORTER_PULL_FRAME, _SAVINGS_FRAME: generic field, the facts of the      *)
(* clearing and of the design as hypotheses); the statements at the type     *)
(* complex are instances. BEAL_JETS_EVENTUALLY_PRICED unfolds the net of     *)
(* the ample budgets by BEAL_JETS_AMPLE_EVENTUALLY (the frame needs a valid  *)
(* budget).                                                                  *)
(* Support of the proofs: BEAL_JB_SAVINGS_RING_DISTRIB, _RING_SCALE,         *)
(* _RING_SPLIT, _RING_SUB_ADD, _TWO_DIV, _ROW_HOM, _MUL_HOM, _ADD_HOM,       *)
(* _HOM_IN, _PULL_STAR, the three statements for an arbitrary frame,         *)
(* _CONTEXT and the tactic BEAL_JB_SAVINGS_CONTEXT_TAC.                      *)
(* Arithmetic priority: real. The natural-number binders m, j are            *)
(* annotated; p is fixed by the predicates.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 42 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_envelope.ml";;
needs "Beal/beal_jet_bounds_optimization.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support of the proofs: ring identities and the additivity of linear       *)
(* combinations.                                                             *)
(* ------------------------------------------------------------------------- *)

(* c (a + b) + d (a' + b') = (c a + d a') + (c b + d b') *)
let BEAL_JB_SAVINGS_RING_DISTRIB = prove
 (`!(r:A ring) c d a b a' b'.
        c IN ring_carrier r /\ d IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r
        ==> ring_add r (ring_mul r c (ring_add r a b))
                       (ring_mul r d (ring_add r a' b')) =
            ring_add r (ring_add r (ring_mul r c a) (ring_mul r d a'))
                       (ring_add r (ring_mul r c b) (ring_mul r d b'))`,
  RING_TAC);;

(* e (c u + d v) = (e c) u + (e d) v *)
let BEAL_JB_SAVINGS_RING_SCALE = prove
 (`!(r:A ring) e c d u v.
        e IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_mul r e (ring_add r (ring_mul r c u) (ring_mul r d v)) =
            ring_add r (ring_mul r (ring_mul r e c) u)
                       (ring_mul r (ring_mul r e d) v)`,
  RING_TAC);;

(* (c + c') u + (d + d') v = (c u + d v) + (c' u + d' v) *)
let BEAL_JB_SAVINGS_RING_SPLIT = prove
 (`!(r:A ring) c c' d d' u v.
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        d IN ring_carrier r /\ d' IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_add r (ring_mul r (ring_add r c c') u)
                       (ring_mul r (ring_add r d d') v) =
            ring_add r (ring_add r (ring_mul r c u) (ring_mul r d v))
                       (ring_add r (ring_mul r c' u) (ring_mul r d' v))`,
  RING_TAC);;

(* (x - x') + x' = x *)
let BEAL_JB_SAVINGS_RING_SUB_ADD = prove
 (`!(r:A ring) x x'.
        x IN ring_carrier r /\ x' IN ring_carrier r
        ==> ring_add r (ring_sub r x x') x' = x`,
  MATCH_ACCEPT_TAC BEAL_JB_GATE_SUB_ADD);;

(* a linear combination of two additive maps into a ring is additive *)
let BEAL_JB_SAVINGS_ROW_HOM = prove
 (`!(G:(idx)group) (r:(idx)ring) f g c d.
        group_homomorphism (G,ring_additive_group r) f /\
        group_homomorphism (G,ring_additive_group r) g /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> group_homomorphism (G,ring_additive_group r)
              (\a. ring_add r (ring_mul r c (f a)) (ring_mul r d (g a)))`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[RING_ADD; RING_MUL; BEAL_JB_SAVINGS_RING_DISTRIB]);;

(* the multiple of an additive map into a ring is additive *)
let BEAL_JB_SAVINGS_MUL_HOM = prove
 (`!(G:(idx)group) (r:(idx)ring) f c.
        group_homomorphism (G,ring_additive_group r) f /\
        c IN ring_carrier r
        ==> group_homomorphism (G,ring_additive_group r)
              (\a. ring_mul r c (f a))`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB]);;

(* the values of an additive map into a ring are in the ring *)
let BEAL_JB_SAVINGS_HOM_IN = prove
 (`!(G:(idx)group) (r:(idx)ring) f a.
        group_homomorphism (G,ring_additive_group r) f /\
        a IN group_carrier G
        ==> f a IN ring_carrier r`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

(* the sum of two additive maps into a ring is additive *)
let BEAL_JB_SAVINGS_ADD_HOM = prove
 (`!(G:(idx)group) (r:(idx)ring) f g.
        group_homomorphism (G,ring_additive_group r) f /\
        group_homomorphism (G,ring_additive_group r) g
        ==> group_homomorphism (G,ring_additive_group r)
              (\a. ring_add r (f a) (g a))`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r (ring_add r a b) (ring_add r c d) =
            ring_add r (ring_add r a c) (ring_add r b d)`) THEN
  ASM_SIMP_TAC[]);;

(* the pull of a star along an additive map (the first step of               *)
(* BEAL_JETS_COEFF_ROW_LE and BEAL_JETS_COEFF_ROW_STAR)                      *)
let BEAL_JB_SAVINGS_PULL_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (Y:I->(idx)group) f Q x.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        x IN ring_carrier r
        ==> beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
              (beal_jets_coeff_star L si X C x Q) f =
            beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
              (\i c. ring_mul (X i) (C x i) (f i c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JB_COEFFICIENTS_GROUPS) THEN
  REWRITE_TAC[beal_jets_coeff_star] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_PULL_PULL; beal_jets_coeff_act; BEAL_JB_COEFFICIENTS_MUL_HOM]);;

(* (2 x) / y = 2 (x / y): a tilt in the form of BEAL_JETS_PRISM_W_POW *)
let BEAL_JB_SAVINGS_TWO_DIV = prove
 (`!x y. (&2 * x) / y = &2 * x / y`,
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations with coefficients.                                    *)
(* ------------------------------------------------------------------------- *)

(* Linear combination of two additive maps *)
let beal_jets_coeff_row = new_definition
 `beal_jets_coeff_row (X:I->(idx)ring) (C:R->I->idx) (f:I->idx->idx)
                      (g:I->idx->idx) (x:R) (y:R) =
    \i a. ring_add (X i) (ring_mul (X i) (C x i) (f i a))
                         (ring_mul (X i) (C y i) (g i a))`;;

(* A row is additive *)
let BEAL_JETS_COEFF_ROW = prove
 (`!(u:(I)net) (r:R ring) X C (Y:I->(idx)group) f g x y.
        beal_jets_coeff u r X C /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (g i)) /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> !i. group_homomorphism (Y i,ring_additive_group (X i))
                  (beal_jets_coeff_row X C f g x y i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_coeff_row] THEN
  ASM_SMT_TAC[BEAL_JB_SAVINGS_ROW_HOM; BEAL_JETS_COEFF_REP]);;

let BEAL_JETS_COEFF_ROW_APPLY = prove
 (`!(X:I->(idx)ring) (C:R->I->idx) f g x y i a.
        beal_jets_coeff_row X C f g x y i a =
        ring_add (X i) (ring_mul (X i) (C x i) (f i a))
                       (ring_mul (X i) (C y i) (g i a))`,
  REWRITE_TAC[beal_jets_coeff_row]);;

let BEAL_JETS_COEFF_ROW_LE = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (Y:I->(idx)group) f g
    Q x y.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (g i)) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
                 (beal_jets_coeff_row X C f g x y))
              (beal_pc_probe_sup
                 (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
                    (beal_jets_coeff_star L si X C x Q) f)
                 (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
                    (beal_jets_coeff_star L si X C y Q) g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  ASM_SIMP_TAC[BEAL_JB_SAVINGS_PULL_STAR] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
    `\i:I. ring_additive_group ((X:I->(idx)ring) i)`; `Q:beal_probe`;
    `\(i:I) (c:idx). ring_mul ((X:I->(idx)ring) i) ((C:R->I->idx) x i)
                              ((f:I->idx->idx) i c)`;
    `\(i:I) (c:idx). ring_mul ((X:I->(idx)ring) i) ((C:R->I->idx) y i)
                              ((g:I->idx->idx) i c)`]
   BEAL_PC_B_PROBE_PULL_ADD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN ASM_SMT_TAC[BEAL_JB_SAVINGS_MUL_HOM];
    REWRITE_TAC[RING_ADDITIVE_GROUP; beal_jets_coeff_row]]);;

let BEAL_JETS_COEFF_ROW_STAR = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (Y:I->(idx)group) f g
    Q x y a.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (g i)) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ a IN ring_carrier r
        ==> beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
              (beal_jets_coeff_star L si X C a Q)
              (beal_jets_coeff_row X C f g x y) =
            beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
              (beal_jets_coeff_row X C f g (ring_mul r a x) (ring_mul r a y))`,
  let row_hom x y =
    MP_TAC(ISPECL
     [`FST(L:beal_series)`; `r:R ring`; `X:I->(idx)ring`; `C:R->I->idx`;
      `Y:I->(idx)group`; `f:I->idx->idx`; `g:I->idx->idx`; x; y]
     BEAL_JETS_COEFF_ROW) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN DISCH_TAC in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  row_hom `x:R` `y:R` THEN
  row_hom `ring_mul r (a:R) x` `ring_mul r (a:R) y` THEN
  ASM_SIMP_TAC[BEAL_JB_SAVINGS_PULL_STAR] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JB_SAVINGS_MUL_HOM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i. (C:R->I->idx) (ring_mul r a x) i =
          ring_mul ((X:I->(idx)ring) i) (C a i) (C x i) /\
          C (ring_mul r a y) i = ring_mul (X i) (C a i) (C y i))
     (FST(L:beal_series))`
  MP_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_AND; BEAL_JETS_COEFF_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_jets_coeff_row] THEN
  ASM_SMT_TAC[BEAL_JB_SAVINGS_RING_SCALE; BEAL_JB_SAVINGS_HOM_IN]);;

let BEAL_JETS_COEFF_ROW_ADD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (Y:I->(idx)group) f g
    Q x y x' y'.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (g i)) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        x' IN ring_carrier r /\ y' IN ring_carrier r
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
                 (beal_jets_coeff_row X C f g (ring_add r x x')
                                              (ring_add r y y')))
              (beal_pc_probe_sup
                 (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
                    Q (beal_jets_coeff_row X C f g x y))
                 (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
                    Q (beal_jets_coeff_row X C f g x' y')))`,
  let row_hom x y =
    MP_TAC(ISPECL
     [`FST(L:beal_series)`; `r:R ring`; `X:I->(idx)ring`; `C:R->I->idx`;
      `Y:I->(idx)group`; `f:I->idx->idx`; `g:I->idx->idx`; x; y]
     BEAL_JETS_COEFF_ROW) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN DISCH_TAC in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_COEFF_REP) THEN
  row_hom `x:R` `y:R` THEN row_hom `x':R` `y':R` THEN
  row_hom `ring_add r (x:R) x'` `ring_add r (y:R) y'` THEN
  SUBGOAL_THEN
   `beal_pc_b_probe_pull (L:beal_series) si Y (\i. ring_additive_group (X i))
      (Q:beal_probe)
      (beal_jets_coeff_row (X:I->(idx)ring) (C:R->I->idx) f g
         (ring_add r x x') (ring_add r y y')) =
    beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
      (\i c. group_mul (ring_additive_group (X i))
               (beal_jets_coeff_row X C f g x y i c)
               (beal_jets_coeff_row X C f g x' y' i c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_CONGR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC BEAL_JB_SAVINGS_ADD_HOM THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `eventually
       (\i. (C:R->I->idx) (ring_add r x x') i =
            ring_add ((X:I->(idx)ring) i) (C x i) (C x' i) /\
            C (ring_add r y y') i = ring_add (X i) (C y i) (C y' i))
       (FST(L:beal_series))`
    MP_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_AND; BEAL_JETS_COEFF_ADD];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[beal_jets_coeff_row; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[BEAL_JB_SAVINGS_RING_SPLIT; BEAL_JB_SAVINGS_HOM_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_PULL_ADD_LE]);;

let BEAL_JETS_COEFF_ROW_MOD = prove
 (`!(L:beal_series) si (X:I->(idx)ring) (r:R ring) C (Y:I->(idx)group) f g
    Q x y x' y' a.
        beal_pc_series L /\ (!i. FINITE (ring_carrier (X i))) /\
        beal_jets_coeff (FST L) r X C /\ beal_pc_groups Y /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (f i)) /\
        (!i. group_homomorphism (Y i,ring_additive_group (X i)) (g i)) /\
        beal_pc_b_probe L si (\i. ring_additive_group (X i)) Q /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        x' IN ring_carrier r /\ y' IN ring_carrier r /\ a IN ring_carrier r /\
        beal_jets_coeff_star L si X C a Q =
        beal_pc_b_probe_bot L si (\i. ring_additive_group (X i)) /\
        ring_divides r a (ring_sub r x x') /\
        ring_divides r a (ring_sub r y y')
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
                 (beal_jets_coeff_row X C f g x y))
              (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i)) Q
                 (beal_jets_coeff_row X C f g x' y'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JB_COEFFICIENTS_GROUPS) THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`; `r:R ring`;
    `C:R->I->idx`; `a:R`; `ring_sub r (x:R) x'`; `Q:beal_probe`]
   BEAL_JETS_COEFF_KILL_DVD) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`; `r:R ring`;
    `C:R->I->idx`; `a:R`; `ring_sub r (y:R) y'`; `Q:beal_probe`]
   BEAL_JETS_COEFF_KILL_DVD) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
  (* the row of the differences is below bot *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`; `r:R ring`;
    `C:R->I->idx`; `Y:I->(idx)group`; `f:I->idx->idx`; `g:I->idx->idx`;
    `Q:beal_probe`; `ring_sub r (x:R) x'`; `ring_sub r (y:R) y'`]
   BEAL_JETS_COEFF_ROW_LE) THEN
  ASM_SIMP_TAC[RING_SUB; BEAL_PC_B_PROBE_PULL_BOT] THEN DISCH_TAC THEN
  (* BEAL_JETS_COEFF_ROW_ADD at the differences and x', y' *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `X:I->(idx)ring`; `r:R ring`;
    `C:R->I->idx`; `Y:I->(idx)group`; `f:I->idx->idx`; `g:I->idx->idx`;
    `Q:beal_probe`; `ring_sub r (x:R) x'`; `ring_sub r (y:R) y'`;
    `x':R`; `y':R`] BEAL_JETS_COEFF_ROW_ADD) THEN
  ASM_SIMP_TAC[RING_SUB; BEAL_JB_SAVINGS_RING_SUB_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si Y
      (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (X i))
         (Q:beal_probe)
         (beal_jets_coeff_row (X:I->(idx)ring) (C:R->I->idx) f g x' y'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[BEAL_JETS_COEFF_ROW];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_SUP_LE; BEAL_PC_PROBE_LE_REFL;
    BEAL_PC_B_PROBE_BOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Blocks of the first two layers.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_FRAME_KILL_FIRST = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\ beal_jets_strip b g
        ==> beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
              (beal_jets_prism_xi P m)
              (beal_jets_frame_block L P b tt si m 1 g) =
            beal_pc_b_probe_bot L si (\i. ring_additive_group (beal_jets_frame_x tt i))`,
  ASM_SMT_TAC[BEAL_JETS_FRAME_KILL_BLOCK; RING_POW_1; BEAL_JETS_PRISM_XI]);;

let BEAL_JETS_FRAME_CAP_BLOCKS = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) g h.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\ beal_jets_strip b h /\ beal_jets_strip_le h g
        ==> beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_pc_probe_sup (beal_jets_frame_block L P b tt si m 1 g)
                                 (beal_jets_frame_block L P b tt si m 2 h)) =
            &(extension_degree (subfield_generated k {},k) I) *
            (beal_jets_strip_area g + beal_jets_strip_area h)`,
  let coeff_inst tms th =
    MP_TAC(ISPECL
     ([`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
       `beal_jets_prism_ring (P:beal_prism)`;
       `beal_jets_frame_c (tt:beal_frame)`] @ tms) th) THEN
    ASM_REWRITE_TAC[] in
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  SUBGOAL_THEN
   `beal_jets_prism_xi (P:beal_prism) m IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_PRISM_XI]; ALL_TAC] THEN
  beal_jets_frame_inst [`m:num`; `1`; `g:real->real`]
    BEAL_JETS_FRAME_BLOCK THEN DISCH_TAC THEN
  beal_jets_frame_inst [`m:num`; `2`; `h:real->real`]
    BEAL_JETS_FRAME_BLOCK THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si
      (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
      (beal_jets_frame_f tt si g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_JETS_FRAME_F) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_b_probe (L:beal_series) si
      (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
      (beal_pc_probe_sup
         (beal_jets_frame_block L (P:beal_prism) b tt si m 1 g)
         (beal_jets_frame_block L P b tt si m 2 h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_SUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the first-layer block is the kernel of xi in F g *)
  beal_jets_frame_inst [`m:num`; `1`; `g:real->real`]
    BEAL_JETS_FRAME_BLOCK_EQ_KER THEN
  ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  (* the kernel of xi in the sup is that block *)
  coeff_inst
   [`beal_jets_prism_xi (P:beal_prism) m`;
    `beal_pc_probe_sup
       (beal_jets_frame_block (L:beal_series) (P:beal_prism) b
          (tt:beal_frame) si m 1 g)
       (beal_jets_frame_block L P b tt si m 2 h)`;
    `beal_jets_frame_f (tt:beal_frame) si g`]
   BEAL_JETS_COEFF_KER_INTERVAL THEN
  REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
     [beal_jets_frame_inst [`m:num`; `1`; `g:real->real`]
        BEAL_JETS_FRAME_BLOCK_LE;
      MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
      EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) si h` THEN
      ASM_SMT_TAC[BEAL_JETS_FRAME_BLOCK_LE; BEAL_JETS_FRAME_F_MONO]];
    DISCH_TAC] THEN
  (* BEAL_JETS_COEFF_CAP_ADD, BEAL_JETS_COEFF_STAR_SUP, *)
  (* BEAL_JETS_FRAME_KILL_FIRST, BEAL_JETS_FRAME_CANCEL_BLOCK *)
  coeff_inst
   [`beal_jets_prism_xi (P:beal_prism) m`;
    `beal_pc_probe_sup
       (beal_jets_frame_block (L:beal_series) (P:beal_prism) b
          (tt:beal_frame) si m 1 g)
       (beal_jets_frame_block L P b tt si m 2 h)`]
   BEAL_JETS_COEFF_CAP_ADD THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  coeff_inst
   [`beal_jets_prism_xi (P:beal_prism) m`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b
       (tt:beal_frame) si m 1 g`;
    `beal_jets_frame_block (L:beal_series) (P:beal_prism) b
       (tt:beal_frame) si m 2 h`]
   BEAL_JETS_COEFF_STAR_SUP THEN
  DISCH_THEN SUBST1_TAC THEN
  beal_jets_frame_inst [`m:num`; `g:real->real`]
    BEAL_JETS_FRAME_KILL_FIRST THEN DISCH_THEN SUBST1_TAC THEN
  beal_jets_frame_inst [`m:num`; `h:real->real`]
    BEAL_JETS_FRAME_CANCEL_BLOCK THEN ASM_SMT_TAC[BEAL_JETS_FRAME_BLOCK; BEAL_PC_B_PROBE_BOT_SUP;
      BEAL_JETS_FRAME_CAP_BLOCK]);;

let BEAL_JETS_FRAME_TILT_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g x t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_prism_at_least k p av P x t
        ==> beal_pc_probe_le
              (beal_jets_coeff_star L si (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 x (beal_jets_frame_block L P b tt si m j g))
              (beal_jets_frame_block L P b tt si m j
                 (beal_jets_strip_tilt g t))`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_jets_prism_at_least]) THEN
  SUBGOAL_THEN `!t. beal_jets_strip b (beal_jets_strip_tilt g t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_TILT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x = ring_0 (beal_jets_prism_ring (P:beal_prism))` THENL
   [ASM_SMT_TAC[BEAL_JETS_COEFF_STAR_ZERO; BEAL_JETS_FRAME_BLOCK; BEAL_PC_B_PROBE_BOT_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg0:K->complex`) THEN
  beal_jets_frame_inst
   [`m:num`; `j:num`; `(m:num,sg0:K->complex)`; `x:R`; `g:real->real`]
   BEAL_JETS_FRAME_BLOCK_TEICH THEN
  ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN DISCH_THEN SUBST1_TAC THEN
  beal_jets_frame_inst
   [`m:num`; `j:num`;
    `beal_jets_strip_tilt g
       (beal_jets_prism_w p av (P:beal_prism) (m:num,sg0:K->complex) x)`;
    `beal_jets_strip_tilt g t`] BEAL_JETS_FRAME_BLOCK_MONO THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_LE_OF_POS THEN
  EXISTS_TAC `b:beal_budget` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_strip_tilt] THEN
  SUBGOAL_THEN
   `t / r <=
    beal_jets_prism_w p av (P:beal_prism) (m:num,sg0:K->complex) x / r`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV2_EQ; BEAL_JETS_SLOT];
    REAL_ARITH_TAC]);;

let BEAL_JETS_FRAME_CEIL_BLOCK = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (m:num) (j:num) g t.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_jets_strip b g /\ beal_jets_strip_ceil g t
        ==> beal_pc_b_probe_ceil L si (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_block L P b tt si m j g) t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_OF_LE THEN
  EXISTS_TAC `beal_jets_frame_f (tt:beal_frame) si g` THEN ASM_SMT_TAC[BEAL_JETS_FRAME_CEIL_F;
    beal_jets_strip_ceil; BEAL_JETS_FRAME_BLOCK_LE]);;

(* The clearing at one branch, for an arbitrary frame: the request of the    *)
(* slot s on the rows ht, cd is below the pull of the star of the jet by     *)
(* the pivot coefficient a along the common row z, t                         *)
(* (BEAL_JETS_COEFF_ROW_STAR twice and BEAL_JETS_COEFF_ROW_MOD)              *)
let BEAL_JB_SAVINGS_CLEARED_BRANCH = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (Y:I->(idx)group) al be s g a z t D U ht cd zz.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        s IN beal_jets_slot k /\ FST s <= beal_jets_budget_shifts b /\
        beal_jets_strip b g /\
        beal_jets_strip_le (beal_jets_strip_rect b D U)
                           (beal_jets_strip_tilt g (&2 * zz)) /\
        a IN ring_carrier (beal_jets_prism_ring P) /\
        t IN ring_carrier (beal_jets_prism_ring P) /\
        ht IN ring_carrier (beal_jets_prism_ring P) /\
        cd IN ring_carrier (beal_jets_prism_ring P) /\
        beal_jets_prism_is_teich P z /\
        ~(z = ring_0 (beal_jets_prism_ring P)) /\
        beal_jets_prism_w p av P s z = zz /\
        ring_divides (beal_jets_prism_ring P)
          (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P s) 2)
          (ring_sub (beal_jets_prism_ring P)
             (ring_mul (beal_jets_prism_ring P)
                (ring_pow (beal_jets_prism_ring P) z 2) ht)
             (ring_mul (beal_jets_prism_ring P) a z)) /\
        ring_divides (beal_jets_prism_ring P)
          (ring_pow (beal_jets_prism_ring P) (beal_jets_prism_eta P s) 2)
          (ring_sub (beal_jets_prism_ring P)
             (ring_mul (beal_jets_prism_ring P)
                (ring_pow (beal_jets_prism_ring P) z 2) cd)
             (ring_mul (beal_jets_prism_ring P) a t))
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_jet L k P b tt si s 2
                    (beal_jets_strip_rect b D U))
                 (beal_jets_coeff_row (beal_jets_frame_x tt)
                    (beal_jets_frame_c tt) al be ht cd))
              (beal_pc_b_probe_pull L si Y
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_coeff_star L si (beal_jets_frame_x tt)
                    (beal_jets_frame_c tt) a
                    (beal_jets_frame_jet L k P b tt si s 2 g))
                 (beal_jets_coeff_row (beal_jets_frame_x tt)
                    (beal_jets_frame_c tt) al be z t))`,
  let le_step_tac th =
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] in
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_eta (P:beal_prism) s IN
    ring_carrier (beal_jets_prism_ring P)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_PRISM_ETA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_is_teich (P:beal_prism)
      (ring_pow (beal_jets_prism_ring P) z 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH_POW]; ALL_TAC] THEN
  (* the square of z is not zero *)
  SUBGOAL_THEN
   `~(ring_pow (beal_jets_prism_ring (P:beal_prism)) z 2 =
      ring_0 (beal_jets_prism_ring P))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `beal_jets_prism_ev (P:beal_prism) s`) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
      `s:num#(K->complex)`] BEAL_JETS_PRISM_EV) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_0; BEAL_JETS_PRISM_EV_IN;
      INTEGRAL_DOMAIN_POW_EQ_0; BEAL_JETS_PRISM_TEICH_NE];
    ALL_TAC] THEN
  (* the strips and the jets *)
  SUBGOAL_THEN
   `beal_jets_strip b (beal_jets_strip_rect b D U) /\
    beal_jets_strip b (beal_jets_strip_tilt g (&2 * zz))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT; BEAL_JETS_STRIP_TILT];
    ALL_TAC] THEN
  beal_jets_frame_inst [`s:num#(K->complex)`; `2`; `g:real->real`]
    BEAL_JETS_FRAME_JET THEN DISCH_TAC THEN
  beal_jets_frame_inst
   [`s:num#(K->complex)`; `2`; `beal_jets_strip_rect b D U`]
    BEAL_JETS_FRAME_JET THEN DISCH_TAC THEN
  beal_jets_frame_inst
   [`s:num#(K->complex)`; `2`; `beal_jets_strip_tilt g (&2 * zz)`]
    BEAL_JETS_FRAME_JET THEN DISCH_TAC THEN
  (* BEAL_JETS_FRAME_JET_TEICH at the square of z, BEAL_JETS_PRISM_W_POW, *)
  (* BEAL_JETS_FRAME_JET_MONO *)
  beal_jets_frame_inst
   [`s:num#(K->complex)`; `2`;
    `ring_pow (beal_jets_prism_ring (P:beal_prism)) z 2`; `g:real->real`]
    BEAL_JETS_FRAME_JET_TEICH THEN
  ASM_SIMP_TAC[BEAL_JETS_PRISM_W_POW] THEN DISCH_TAC THEN
  beal_jets_frame_inst
   [`s:num#(K->complex)`; `2`; `beal_jets_strip_rect b D U`;
    `beal_jets_strip_tilt g (&2 * zz)`] BEAL_JETS_FRAME_JET_MONO THEN
  DISCH_TAC THEN
  (* the rows are additive *)
  MP_TAC(ISPECL
   [`FST(L:beal_series)`; `beal_jets_prism_ring (P:beal_prism)`;
    `beal_jets_frame_x (tt:beal_frame)`; `beal_jets_frame_c (tt:beal_frame)`;
    `Y:I->(idx)group`; `al:I->idx->idx`; `be:I->idx->idx`; `ht:R`; `cd:R`]
   BEAL_JETS_COEFF_ROW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* BEAL_PC_B_PROBE_PULL_MONO of this inequality *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
    `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    `beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism) b
       (tt:beal_frame) si s 2 (beal_jets_strip_rect b D U)`;
    `beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism) b
       (tt:beal_frame) si s 2 (beal_jets_strip_tilt g (&2 * zz))`;
    `beal_jets_coeff_row (beal_jets_frame_x (tt:beal_frame))
       (beal_jets_frame_c tt) (al:I->idx->idx) be (ht:R) cd`]
   BEAL_PC_B_PROBE_PULL_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN le_step_tac THEN
  (* BEAL_JETS_COEFF_ROW_STAR at the square of z and at a *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
    `beal_jets_prism_ring (P:beal_prism)`; `beal_jets_frame_c (tt:beal_frame)`;
    `Y:I->(idx)group`; `al:I->idx->idx`; `be:I->idx->idx`;
    `beal_jets_frame_jet (L:beal_series) (k:K ring) (P:beal_prism) b
       (tt:beal_frame) si s 2 g`;
    `ht:R`; `cd:R`; `ring_pow (beal_jets_prism_ring (P:beal_prism)) z 2`]
   BEAL_JETS_COEFF_ROW_STAR) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_COEFF_ROW_STAR] THEN
  (* BEAL_JETS_COEFF_ROW_MOD, BEAL_JETS_FRAME_KILL_JET, two divisibilities *)
  MATCH_MP_TAC BEAL_JETS_COEFF_ROW_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`beal_jets_prism_ring (P:beal_prism)`;
    `ring_pow (beal_jets_prism_ring (P:beal_prism))
       (beal_jets_prism_eta P s) 2`] THEN
  ASM_SMT_TAC[RING_MUL; RING_POW; BEAL_JETS_FRAME_KILL_JET]);;

(* The facts that the proofs at the type complex take from the complex       *)
(* block of hypotheses                                                       *)
let BEAL_JB_SAVINGS_CONTEXT = prove
 (`!k emb s v (P:beal_prism_cx).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P
        ==> number_field k /\
            prime (tr_arith_fin_place_res_prime k v) /\
            FINITE (group_carrier
                      (galois_group (subfield_generated k {},k) I)) /\
            (!ta (m:num).
                ta IN group_carrier
                        (galois_group (subfield_generated k {},k) I)
                ==> beal_jets_branch k (\x. x) m ta IN beal_jets_slot k /\
                    FST (beal_jets_branch k (\x. x) m ta) = m /\
                    beal_jets_prism_of P (beal_jets_hot s v ta) IN
                    ring_carrier (beal_jets_prism_ring P) /\
                    beal_jets_prism_of P (beal_jets_cold s v ta) IN
                    ring_carrier (beal_jets_prism_ring P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_place_abs_emb k v (\x:complex. x)
      ((emb:(complex->bool)->complex->real) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ID; beal_spectral_field; beal_spectral_place_emb];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `v:complex->bool`; `\x:complex. x`;
    `(emb:(complex->bool)->complex->real) v`; `m:num`;
    `ta:complex->complex`] BEAL_JETS_BRANCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_HOT; MATCH_MP_TAC BEAL_JETS_COLD] THEN
  EXISTS_TAC `emb:(complex->bool)->complex->real` THEN ASM_REWRITE_TAC[]);;

(* The tactic that adds the facts of BEAL_JB_SAVINGS_CONTEXT to the          *)
(* assumptions of a goal with the complex block of hypotheses                *)
let BEAL_JB_SAVINGS_CONTEXT_TAC : tactic =
  fun (asl,w as gl) ->
    let named n (_,th) =
      let hd,_ = strip_comb(concl th) in
      is_const hd && fst(dest_const hd) = n
    and place (_,th) =
      let c = concl th in
      is_binary "IN" c &&
      (let hd,_ = strip_comb(rand c) in
       is_const hd && fst(dest_const hd) = "tr_arith_fin_place") in
    let pick f = snd(find f asl) in
    let th = end_itlist CONJ
     [pick (named "beal_spectral_field");
      pick (named "beal_spectral_place_emb");
      pick (named "beal_spectral_input");
      pick place;
      pick (named "beal_jets_prism")] in
    STRIP_ASSUME_TAC (MATCH_MP BEAL_JB_SAVINGS_CONTEXT th) gl;;

(* ------------------------------------------------------------------------- *)
(* The tile request.                                                         *)
(* ------------------------------------------------------------------------- *)

(* Requests on the linear rows of the slots *)
let beal_jets_frame_requests = new_definition
 `beal_jets_frame_requests (L:beal_series) (k:complex ring)
                           (P:beal_prism_cx)
                           (b:beal_budget) tt (Y:I->(idx)group)
                           (al:I->idx->idx) (be:I->idx->idx) (si:beal_sector)
                           (s:beal_input) (v:complex->bool) (D:beal_band)
                           (m:num) (U:real) =
    beal_pc_b_probe_fsup L si Y
      (group_carrier (galois_group (subfield_generated k {},k) I))
      (\ta. beal_pc_b_probe_pull L si Y
              (\i. ring_additive_group (beal_jets_frame_x tt i))
              (beal_jets_frame_jet L k P b tt si
                 (beal_jets_branch k (\x. x) m ta) 2
                 (beal_jets_strip_rect b D U))
              (beal_jets_coeff_row (beal_jets_frame_x tt) (beal_jets_frame_c tt)
                 al be (beal_jets_prism_of P (beal_jets_hot s v ta))
                 (beal_jets_prism_of P (beal_jets_cold s v ta))))`;;

(* The requests are a bounded probe on Y *)
let BEAL_JETS_FRAME_REQUESTS = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (Y:I->(idx)group) al be si D (m:num) U.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i))
        ==> beal_pc_b_probe L si Y
              (beal_jets_frame_requests L k P b tt Y al be si s v D m U)`,
  let pv = `tr_arith_fin_place_res_prime (k:complex ring) v`
  and av = `(emb:(complex->bool)->complex->real) v` in
  REPEAT STRIP_TAC THEN BEAL_JB_SAVINGS_CONTEXT_TAC THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_requests] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_FSUP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `m:num` o MATCH_MP th)) THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_FRAME_JET THEN
    MAP_EVERY EXISTS_TAC [pv; av] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT];
    MATCH_MP_TAC BEAL_JETS_COEFF_ROW THEN
    FIRST_ASSUM(fun th ->
      let hd,args = strip_comb(concl th) in
      if is_const hd && fst(dest_const hd) = "beal_jets_coeff"
      then MAP_EVERY EXISTS_TAC [el 0 args; el 1 args] else NO_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* The common argument *)
let beal_jets_frame_common = new_definition
 `beal_jets_frame_common (P:beal_prism) (tt:beal_frame) (al:I->idx->idx)
                         (be:I->idx->idx) (m:num) (cl:beal_clearing) =
    beal_jets_coeff_row (beal_jets_frame_x tt) (beal_jets_frame_c tt) al be
      (beal_jets_clearing_z cl)
      (ring_add (beal_jets_prism_ring P) (beal_jets_clearing_t0 cl)
         (ring_mul (beal_jets_prism_ring P) (beal_jets_prism_xi P m)
                   (beal_jets_clearing_t1 cl)))`;;

(* The common argument is additive *)
let BEAL_JETS_FRAME_COMMON = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (Y:I->(idx)group) al be (m:num) (cl:beal_clearing).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_jets_clearing k emb s v P m cl
        ==> !i. group_homomorphism
                  (Y i,ring_additive_group (beal_jets_frame_x tt i))
                  (beal_jets_frame_common P tt al be m cl i)`,
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  REWRITE_TAC[beal_jets_frame_common] THEN
  SPEC_TAC(`i:I`,`i:I`) THEN
  MATCH_MP_TAC BEAL_JETS_COEFF_ROW THEN
  FIRST_ASSUM(fun th ->
    let hd,args = strip_comb(concl th) in
    if is_const hd && fst(dest_const hd) = "beal_jets_coeff"
    then MAP_EVERY EXISTS_TAC [el 0 args; el 1 args] else NO_TAC) THEN
  ASM_SMT_TAC[BEAL_JETS_CLEARING_VALUE; BEAL_JETS_CLEARING_DERIV; BEAL_JETS_CLEARING_TEICH;
    beal_jets_prism_at_least; BEAL_JETS_PRISM_IS_TEICH; RING_ADD; RING_MUL; BEAL_JETS_PRISM_XI]);;

let BEAL_JETS_FRAME_CLEARED = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (Y:I->(idx)group) al be si D (m:num) (cl:beal_clearing) de A U H B.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_jets_clearing k emb s v P m cl /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_design (tr_arith_fin_place_res_prime k v) b D m (beal_spectral_input_flag s v) A U
          (beal_jets_clearing_big_z cl) H B de
        ==> beal_pc_probe_le
              (beal_jets_frame_requests L k P b tt Y al be si s v D m U)
              (beal_pc_b_probe_pull L si Y
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_envelope L k P b tt m cl si
                    (beal_jets_design_g de))
                 (beal_jets_frame_common P tt al be m cl))`,
  let cx = inst [`:complex`,`:K`] in
  let pv = `tr_arith_fin_place_res_prime (k:complex ring) v`
  and av = `(emb:(complex->bool)->complex->real) v` in
  let pp = cx `P:beal_prism` and tt = cx `tt:beal_frame` in
  let br = `beal_jets_branch (k:complex ring) (\x. x) m ta` in
  let ht = mk_comb(cx `beal_jets_prism_of (P:beal_prism)`,
                   `beal_jets_hot s v ta`)
  and cd = mk_comb(cx `beal_jets_prism_of (P:beal_prism)`,
                   `beal_jets_cold s v ta`)
  and tm =
    cx `ring_add (beal_jets_prism_ring (P:beal_prism))
          (beal_jets_clearing_t0 (cl:beal_clearing))
          (ring_mul (beal_jets_prism_ring P) (beal_jets_prism_xi P m)
                    (beal_jets_clearing_t1 cl))` in
  let le_step_tac th =
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] in
  REPEAT STRIP_TAC THEN BEAL_JB_SAVINGS_CONTEXT_TAC THEN
  BEAL_JETS_FRAME_TYPING_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_DESIGN_G) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[BEAL_JB_SAVINGS_TWO_DIV] o
    MATCH_MP BEAL_JETS_DESIGN_TARGET) THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [BEAL_JETS_CLEARING_A; BEAL_JETS_CLEARING_TEICH; BEAL_JETS_CLEARING_NE; BEAL_JETS_CLEARING_W;
    BEAL_JETS_CLEARING_ALPHA; BEAL_JETS_CLEARING_BETA] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):R->(R->bool)->bool`,tm),
            cx `ring_carrier (beal_jets_prism_ring (P:beal_prism))`))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CLEARING_VALUE; BEAL_JETS_CLEARING_DERIV; beal_jets_prism_at_least;
     RING_ADD; BEAL_JETS_PRISM_IS_TEICH; RING_MUL; BEAL_JETS_PRISM_XI];
    ALL_TAC] THEN
  (* the common row is additive, the envelope a bounded probe *)
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`;
    `emb:(complex->bool)->complex->real`; `s:beal_input`; `v:complex->bool`;
    pp; `b:beal_budget`; tt; `Y:I->(idx)group`; `al:I->idx->idx`;
    `be:I->idx->idx`; `m:num`; `cl:beal_clearing`]
   BEAL_JETS_FRAME_COMMON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`;
    `emb:(complex->bool)->complex->real`; `s:beal_input`; `v:complex->bool`;
    pp; `b:beal_budget`; tt; `m:num`; `cl:beal_clearing`; `si:beal_sector`;
    `beal_jets_design_g de`] BEAL_JETS_FRAME_ENVELOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`;
    cx `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`;
    cx `beal_jets_frame_envelope (L:beal_series) (k:K ring) (P:beal_prism) b
          (tt:beal_frame) m (cl:beal_clearing) si (beal_jets_design_g de)`;
    cx `beal_jets_frame_common (P:beal_prism) (tt:beal_frame)
          (al:I->idx->idx) be m (cl:beal_clearing)`]
   BEAL_PC_B_PROBE_PULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_jets_frame_requests] THEN
  ASM_SIMP_TAC[BEAL_PC_B_PROBE_FSUP_LE] THEN
  X_GEN_TAC `ta:complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `m:num` o MATCH_MP th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_frame_common]) THEN
  REWRITE_TAC[beal_jets_frame_common] THEN
  (* the branch of ta *)
  MP_TAC(ISPECL
   [`L:beal_series`; `k:complex ring`; pv; av; pp; `b:beal_budget`; tt;
    `si:beal_sector`; `Y:I->(idx)group`; `al:I->idx->idx`; `be:I->idx->idx`;
    br; `beal_jets_design_g de`; `beal_jets_clearing_a (cl:beal_clearing)`;
    `beal_jets_clearing_z (cl:beal_clearing)`; tm; `D:beal_band`; `U:real`;
    ht; cd;
    `beal_jets_clearing_big_z (cl:beal_clearing) /
     beal_jets_factor (tr_arith_fin_place_res_prime (k:complex ring) v) m`]
   BEAL_JB_SAVINGS_CLEARED_BRANCH) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN le_step_tac THEN
  (* BEAL_JETS_FRAME_LE_ENVELOPE under the pull *)
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `beal_jets_branch (k:complex ring) (\x. x) m ta IN beal_jets_slot k` THEN
  REWRITE_TAC[beal_jets_branch; BEAL_JETS_SLOT] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_COEFF_STAR THEN
    FIRST_ASSUM(fun th ->
      let hd,args = strip_comb(concl th) in
      if is_const hd && fst(dest_const hd) = "beal_jets_coeff"
      then EXISTS_TAC (el 1 args) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[BEAL_JETS_FRAME_JET; BEAL_JETS_SLOT];
    ASM_SIMP_TAC[BEAL_JETS_FRAME_LE_ENVELOPE]]);;

(* Supply of frame probes on a form up to height t *)
let beal_jets_frame_covers = new_definition
 `beal_jets_frame_covers (L:beal_series) (tt:beal_frame) (Y:I->(idx)group)
                         (si:beal_sector) (al:I->idx->idx) (G:beal_probe)
                         (t:real) <=>
    !Q. beal_pc_b_probe L si (\i. ring_additive_group (beal_jets_frame_x tt i)) Q /\
        beal_pc_b_probe_ceil L si (\i. ring_additive_group (beal_jets_frame_x tt i)) Q t
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y (\i. ring_additive_group (beal_jets_frame_x tt i)) Q al)
              G`;;

(* Extra first-layer request on beta *)
let beal_jets_frame_extra = new_definition
 `beal_jets_frame_extra (L:beal_series) (P:beal_prism) (b:beal_budget)
                        (tt:beal_frame) (Y:I->(idx)group) (si:beal_sector)
                        (m:num) (de:beal_design) (be:I->idx->idx) =
    beal_pc_b_probe_pull L si Y (\i. ring_additive_group (beal_jets_frame_x tt i))
      (beal_jets_frame_block L P b tt si m 1 (beal_jets_design_extra de)) be`;;

(* Two shorter profiles *)
let beal_jets_frame_shorter = new_definition
 `beal_jets_frame_shorter (L:beal_series) (P:beal_prism) (b:beal_budget)
                          (tt:beal_frame) (si:beal_sector) (m:num)
                          (de:beal_design) =
    beal_pc_probe_sup
      (beal_jets_frame_block L P b tt si m 1 (beal_jets_design_h1 de))
      (beal_jets_frame_block L P b tt si m 2 (beal_jets_design_h2 de))`;;

(* The pull of the shorter profiles for an arbitrary frame: what the proof   *)
(* uses of the clearing are the three Teichmuller elements z, t0, t1 with    *)
(* their lower bounds                                                        *)
let BEAL_JB_SAVINGS_SHORTER_PULL_FRAME = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (Y:I->(idx)group) al be (m:num) de fl A U Z H B D G z t0 t1.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_pc_b_probe L si Y G /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_design p b D m fl A U Z H B de /\
        beal_jets_prism_at_least k p av P z (Z / beal_jets_factor p m) /\
        beal_jets_prism_at_least k p av P t0
          ((Z + beal_spectral_flag_c fl) / beal_jets_factor p m) /\
        beal_jets_prism_at_least k p av P t1
          ((Z + beal_spectral_flag_d fl) / beal_jets_factor p m) /\
        beal_jets_frame_covers L tt Y si al G
          (A + beal_spectral_flag_w fl / &2) /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w fl / &2)
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_shorter L P b tt si m de)
                 (beal_jets_coeff_row (beal_jets_frame_x tt)
                    (beal_jets_frame_c tt) al be z
                    (ring_add (beal_jets_prism_ring P) t0
                       (ring_mul (beal_jets_prism_ring P)
                          (beal_jets_prism_xi P m) t1))))
              (beal_pc_probe_sup
                 (beal_jets_frame_extra L P b tt Y si m de be) G)`,
  let rr = `beal_jets_prism_ring (P:beal_prism)`
  and xi = `beal_jets_prism_xi (P:beal_prism) m`
  and xg = `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`
  and h1 = `beal_jets_design_h1 de` and h2 = `beal_jets_design_h2 de`
  and ex = `beal_jets_design_extra de` in
  let blk j g =
    vsubst [j,`jj:num`; g,`gg:real->real`]
     `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
        si m jj gg`
  and star a q =
    vsubst [a,`aa:R`; q,`qq:beal_probe`]
     `beal_jets_coeff_star (L:beal_series) si
        (beal_jets_frame_x (tt:beal_frame)) (beal_jets_frame_c tt)
        (aa:R) qq`
  and sup q q' =
    vsubst [q,`qq:beal_probe`; q',`qq':beal_probe`]
     `beal_pc_probe_sup (qq:beal_probe) qq'`
  and pull q f =
    vsubst [q,`qq:beal_probe`; f,`ff:I->idx->idx`]
     `beal_pc_b_probe_pull (L:beal_series) si (Y:I->(idx)group)
        (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
        qq (ff:I->idx->idx)`
  and tilt g t =
    vsubst [g,`gg:real->real`; t,`uu:real`] `beal_jets_strip_tilt gg uu` in
  let zf = `Z / beal_jets_factor p m`
  and cf = `(Z + beal_spectral_flag_c fl) / beal_jets_factor p m`
  and df = `(Z + beal_spectral_flag_d fl) / beal_jets_factor p m` in
  let b11 = blk `1` h1 and b22 = blk `2` h2 and b21 = blk `2` h1
  and b12 = blk `1` h2 and bex = blk `1` ex in
  let sh = sup b11 b22 in
  let xt1 = vsubst [rr,`r:R ring`; xi,`x:R`] `ring_mul (r:R ring) x t1` in
  let tsum = vsubst [rr,`r:R ring`; xt1,`y:R`] `ring_add (r:R ring) t0 y` in
  let coeff_inst tms th =
    MP_TAC(ISPECL
     ([`L:beal_series`; `si:beal_sector`; `beal_jets_frame_x (tt:beal_frame)`;
       rr; `beal_jets_frame_c (tt:beal_frame)`] @ tms) th) THEN
    ASM_REWRITE_TAC[] in
  let rec probe_tac gl =
   (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    (MATCH_MP_TAC BEAL_JETS_COEFF_STAR THEN EXISTS_TAC rr THEN
     ASM_REWRITE_TAC[] THEN probe_tac) ORELSE
    (MATCH_MP_TAC BEAL_PC_B_PROBE_SUP THEN ASM_REWRITE_TAC[] THEN
     CONJ_TAC THEN probe_tac) ORELSE
    (MATCH_MP_TAC BEAL_JETS_FRAME_BLOCK THEN
     MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `av:complex->real`] THEN
     ASM_REWRITE_TAC[])) gl in
  let le_trans_tac tm =
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC tm THEN CONJ_TAC
  and le_step_tac th =
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]
  and covers_tac =
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [beal_jets_frame_covers]) in
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [BEAL_JETS_DESIGN_H1; BEAL_JETS_DESIGN_H2; BEAL_JETS_DESIGN_EXTRA; BEAL_JETS_DESIGN_ORDER;
    BEAL_JETS_DESIGN_ALPHA; BEAL_JETS_DESIGN_BETA1; BEAL_JETS_DESIGN_BETA2;
    BEAL_JETS_DESIGN_DERIV] THEN
  SUBGOAL_THEN
   `(!t. beal_jets_strip b
           (beal_jets_strip_tilt (beal_jets_design_h1 de) t)) /\
    (!t. beal_jets_strip b
           (beal_jets_strip_tilt (beal_jets_design_h2 de) t))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_JETS_STRIP_TILT]; ALL_TAC] THEN
  (* the elements of the prism ring *)
  SUBGOAL_THEN
   `(z:R) IN ring_carrier (beal_jets_prism_ring (P:beal_prism)) /\
    (t0:R) IN ring_carrier (beal_jets_prism_ring P) /\
    (t1:R) IN ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_xi P m IN ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_prism_at_least; BEAL_JETS_PRISM_IS_TEICH; BEAL_JETS_PRISM_XI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(mk_comb(mk_comb(`(IN):R->(R->bool)->bool`,xt1),
                    mk_comb(`ring_carrier:R ring->R->bool`,rr)),
            mk_comb(mk_comb(`(IN):R->(R->bool)->bool`,tsum),
                    mk_comb(`ring_carrier:R ring->R->bool`,rr))))
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[beal_jets_frame_shorter; beal_jets_frame_extra] THEN
  (* BEAL_JETS_COEFF_ROW_LE *)
  coeff_inst
   [`Y:I->(idx)group`; `al:I->idx->idx`; `be:I->idx->idx`; sh; `z:R`; tsum]
   BEAL_JETS_COEFF_ROW_LE THEN
  ANTS_TAC THENL [probe_tac; DISCH_THEN le_step_tac] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
   [(* the part on alpha is supplied by G *)
    le_trans_tac `G:beal_probe` THENL
     [ALL_TAC; REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_RIGHT]] THEN
    covers_tac THEN CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_OF_LE THEN
    EXISTS_TAC (blk `2` (tilt h1 zf)) THEN CONJ_TAC THENL
     [beal_jets_frame_inst
       [`m:num`; `2`; tilt h1 zf; `A + beal_spectral_flag_w fl / &2`]
       BEAL_JETS_FRAME_CEIL_BLOCK;
      ALL_TAC] THEN
    le_trans_tac (star `z:R` b21) THENL
     [MATCH_MP_TAC BEAL_JETS_COEFF_STAR_MONO THEN EXISTS_TAC rr THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
      CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
      ASM_SMT_TAC[BEAL_PC_PROBE_SUP_LE; BEAL_JETS_FRAME_BLOCK_ONE_LE_TWO;
        BEAL_JETS_FRAME_BLOCK_MONO];
      beal_jets_frame_inst [`m:num`; `2`; h1; `z:R`; zf]
        BEAL_JETS_FRAME_TILT_BLOCK];
    ALL_TAC] THEN
  (* the part on beta: BEAL_JETS_COEFF_STAR_ADD under the pull, *)
  (* BEAL_PC_B_PROBE_PULL_SUP *)
  le_trans_tac (pull (sup (star `t0:R` sh) (star xt1 sh)) `be:I->idx->idx`)
  THENL
   [MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
    CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
    MATCH_MP_TAC BEAL_JETS_COEFF_STAR_ADD THEN ASM_REWRITE_TAC[] THEN
    probe_tac;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; xg;
    star `t0:R` sh; star xt1 sh; `be:I->idx->idx`]
   BEAL_PC_B_PROBE_PULL_SUP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONJ_TAC THEN probe_tac; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
   [(* t0: BEAL_JETS_COEFF_STAR_SUP, BEAL_PC_B_PROBE_PULL_SUP *)
    coeff_inst [`t0:R`; b11; b22] BEAL_JETS_COEFF_STAR_SUP THEN
    ANTS_TAC THENL [CONJ_TAC THEN probe_tac; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; xg;
      star `t0:R` b11; star `t0:R` b22; `be:I->idx->idx`]
     BEAL_PC_B_PROBE_PULL_SUP) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONJ_TAC THEN probe_tac; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
     [le_trans_tac (pull bex `be:I->idx->idx`) THENL
       [ALL_TAC; REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT]] THEN
      MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
      CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
      le_trans_tac (blk `1` (tilt h1 cf)) THENL
       [beal_jets_frame_inst [`m:num`; `1`; h1; `t0:R`; cf]
          BEAL_JETS_FRAME_TILT_BLOCK;
        beal_jets_frame_inst [`m:num`; `1`; tilt h1 cf; ex]
          BEAL_JETS_FRAME_BLOCK_MONO];
      le_trans_tac `G:beal_probe` THENL
       [ALL_TAC; REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_RIGHT]] THEN
      covers_tac THEN CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
      MATCH_MP_TAC BEAL_PC_B_PROBE_CEIL_OF_LE THEN
      EXISTS_TAC (blk `2` (tilt h2 cf)) THEN CONJ_TAC THENL
       [beal_jets_frame_inst
         [`m:num`; `2`; tilt h2 cf; `A - beal_spectral_flag_w fl / &2`]
         BEAL_JETS_FRAME_CEIL_BLOCK;
        beal_jets_frame_inst [`m:num`; `2`; h2; `t0:R`; cf]
          BEAL_JETS_FRAME_TILT_BLOCK]];
    ALL_TAC] THEN
  (* xi t1: BEAL_JETS_COEFF_STAR_MUL, BEAL_JETS_COEFF_STAR_SUP, *)
  (* BEAL_JETS_FRAME_KILL_FIRST, BEAL_JETS_FRAME_CANCEL_BLOCK *)
  coeff_inst [xi; `t1:R`; sh] BEAL_JETS_COEFF_STAR_MUL THEN
  ANTS_TAC THENL [probe_tac; DISCH_THEN SUBST1_TAC] THEN
  coeff_inst [xi; b11; b22] BEAL_JETS_COEFF_STAR_SUP THEN
  ANTS_TAC THENL [CONJ_TAC THEN probe_tac; DISCH_THEN SUBST1_TAC] THEN
  beal_jets_frame_inst [`m:num`; h1] BEAL_JETS_FRAME_KILL_FIRST THEN
  DISCH_THEN SUBST1_TAC THEN
  beal_jets_frame_inst [`m:num`; h2] BEAL_JETS_FRAME_CANCEL_BLOCK THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`L:beal_series`; `si:beal_sector`; xg; b12]
    BEAL_PC_B_PROBE_BOT_SUP) THEN
  ANTS_TAC THENL [probe_tac; DISCH_THEN SUBST1_TAC] THEN
  le_trans_tac (pull bex `be:I->idx->idx`) THENL
   [ALL_TAC; REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT]] THEN
  MATCH_MP_TAC BEAL_PC_B_PROBE_PULL_MONO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
  CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
  le_trans_tac (blk `1` (tilt h2 df)) THENL
   [beal_jets_frame_inst [`m:num`; `1`; h2; `t1:R`; df]
      BEAL_JETS_FRAME_TILT_BLOCK;
    beal_jets_frame_inst [`m:num`; `1`; tilt h2 df; ex]
      BEAL_JETS_FRAME_BLOCK_MONO]);;

let BEAL_JETS_FRAME_SHORTER_PULL = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (Y:I->(idx)group) al be si D (m:num) (cl:beal_clearing) de A U H B
    G.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_pc_b_probe L si Y G /\
        beal_jets_clearing k emb s v P m cl /\
        beal_jets_design (tr_arith_fin_place_res_prime k v) b D m (beal_spectral_input_flag s v) A U
          (beal_jets_clearing_big_z cl) H B de /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_frame_covers L tt Y si al G
          (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)
        ==> beal_pc_probe_le
              (beal_pc_b_probe_pull L si Y
                 (\i. ring_additive_group (beal_jets_frame_x tt i))
                 (beal_jets_frame_shorter L P b tt si m de)
                 (beal_jets_frame_common P tt al be m cl))
              (beal_pc_probe_sup
                 (beal_jets_frame_extra L P b tt Y si m de be) G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_frame_common] THEN
  MATCH_MP_TAC BEAL_JB_SAVINGS_SHORTER_PULL_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`k:complex ring`; `tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`;
    `beal_spectral_input_flag s v`; `A:real`; `U:real`;
    `beal_jets_clearing_big_z (cl:beal_clearing)`; `H:real`; `B:real`;
    `D:beal_band`] THEN
  ASM_SMT_TAC[BEAL_JETS_CLEARING_VALUE; BEAL_JETS_CLEARING_DERIV; BEAL_JETS_CLEARING_TEICH;
    BEAL_JETS_CLEARING_W; beal_jets_prism_at_least]);;

(* The savings for an arbitrary frame: the requests Rq, the envelope En and  *)
(* the common map cm enter through three inequalities only (those of         *)
(* BEAL_JETS_FRAME_CLEARED, BEAL_JETS_FRAME_SHORTER_PULL and                 *)
(* BEAL_JETS_CLEARING_CONTAINS)                                              *)
let BEAL_JB_SAVINGS_SAVINGS_FRAME = prove
 (`!(L:beal_series) (k:K ring) p av (P:beal_prism) b (tt:beal_frame) si
    (Y:I->(idx)group) be (m:num) de fl A U Z H B D G cm Rq En.
        beal_pc_series L /\ beal_jets_prism k p av P /\ beal_jets_budget p b /\
        beal_jets_frame L k p av P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (cm i)) /\
        beal_pc_b_probe L si Y G /\ beal_pc_b_probe L si Y Rq /\
        beal_pc_b_probe L si
          (\i. ring_additive_group (beal_jets_frame_x tt i)) En /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_design p b D m fl A U Z H B de /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w fl / &2) /\
        beal_pc_probe_le Rq
          (beal_pc_b_probe_pull L si Y
             (\i. ring_additive_group (beal_jets_frame_x tt i)) En cm) /\
        beal_pc_probe_le
          (beal_pc_b_probe_pull L si Y
             (\i. ring_additive_group (beal_jets_frame_x tt i))
             (beal_jets_frame_shorter L P b tt si m de) cm)
          (beal_pc_probe_sup (beal_jets_frame_extra L P b tt Y si m de be) G) /\
        beal_pc_probe_le
          (beal_jets_frame_block L P b tt si m 2
             (beal_jets_strip_tilt (beal_jets_design_g de) B)) En
        ==> beal_pc_b_probe_defect L si Y Rq G <=
            (beal_pc_b_probe_cap L si
               (\i. ring_additive_group (beal_jets_frame_x tt i)) En -
             &(extension_degree (subfield_generated k {},k) I) *
             (beal_jets_strip_area (beal_jets_design_h1 de) +
              beal_jets_strip_area (beal_jets_design_h2 de))) +
            &(extension_degree (subfield_generated k {},k) I) *
            (beal_jets_strip_area (beal_jets_design_extra de) -
             beal_jets_strip_area (beal_jets_design_free de))`,
  let xg = `\i:I. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i)`
  and h1 = `beal_jets_design_h1 de` and h2 = `beal_jets_design_h2 de`
  and ex = `beal_jets_design_extra de` and fr = `beal_jets_design_free de`
  and tg = `beal_jets_strip_tilt (beal_jets_design_g de) B` in
  let blk j g =
    vsubst [j,`jj:num`; g,`gg:real->real`]
     `beal_jets_frame_block (L:beal_series) (P:beal_prism) b (tt:beal_frame)
        si m jj gg`
  and sup q q' =
    vsubst [q,`qq:beal_probe`; q',`qq':beal_probe`]
     `beal_pc_probe_sup (qq:beal_probe) qq'`
  and pull q f =
    vsubst [q,`qq:beal_probe`; f,`ff:I->idx->idx`]
     `beal_pc_b_probe_pull (L:beal_series) si (Y:I->(idx)group)
        (\i. ring_additive_group (beal_jets_frame_x (tt:beal_frame) i))
        qq (ff:I->idx->idx)` in
  let b11 = blk `1` h1 and b22 = blk `2` h2 and b21 = blk `2` h1
  and bex = blk `1` ex and bfr = blk `1` fr and btg = blk `2` tg in
  let sh = sup b11 b22 and xe = pull bex `be:I->idx->idx` in
  let rec probe_tac gl =
   (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    (MATCH_MP_TAC BEAL_PC_B_PROBE_SUP THEN ASM_REWRITE_TAC[] THEN
     REPEAT CONJ_TAC THEN probe_tac) ORELSE
    (MATCH_MP_TAC BEAL_PC_B_PROBE_PULL THEN ASM_REWRITE_TAC[] THEN
     probe_tac) ORELSE
    (MATCH_MP_TAC BEAL_JETS_FRAME_BLOCK THEN
     MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `av:complex->real`] THEN
     ASM_REWRITE_TAC[])) gl in
  let le_trans_tac tm =
    MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN EXISTS_TAC tm THEN CONJ_TAC in
  REPEAT STRIP_TAC THEN BEAL_JETS_FRAME_TYPING_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [BEAL_JETS_DESIGN_G; BEAL_JETS_DESIGN_H1; BEAL_JETS_DESIGN_H2; BEAL_JETS_DESIGN_EXTRA;
    BEAL_JETS_DESIGN_FREE; BEAL_JETS_DESIGN_ORDER; BEAL_JETS_DESIGN_SHORTER;
    BEAL_JETS_DESIGN_FREE_LE; BEAL_JETS_DESIGN_COLD] THEN
  SUBGOAL_THEN
   `beal_jets_strip b (beal_jets_strip_tilt (beal_jets_design_g de) B)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_JETS_STRIP_TILT]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [beal_jets_frame_shorter; beal_jets_frame_extra]) THEN
  (* the triangle inequality through extra sup G *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; `Rq:beal_probe`;
    sup xe `G:beal_probe`; `G:beal_probe`] BEAL_PC_B_PROBE_DEFECT_TRIANGLE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [probe_tac; ALL_TAC] THEN
  (* the first term: the clearing, the pull of the shorter profiles, *)
  (* BEAL_PC_B_PROBE_DEFECT_PULL_LE, BEAL_JETS_FRAME_CAP_BLOCKS *)
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; `Rq:beal_probe`;
    sup xe `G:beal_probe`; pull `En:beal_probe` `cm:I->idx->idx`;
    pull sh `cm:I->idx->idx`] BEAL_PC_B_PROBE_DEFECT_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN probe_tac; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; xg;
    `En:beal_probe`; sh; `cm:I->idx->idx`] BEAL_PC_B_PROBE_DEFECT_PULL_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [probe_tac; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; xg; `En:beal_probe`; sh]
   BEAL_PC_B_PROBE_DEFECT_OF_GE) THEN
  ANTS_TAC THENL
   [le_trans_tac btg THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN CONJ_TAC THENL
     [le_trans_tac b21 THENL
       [beal_jets_frame_inst [`m:num`; h1] BEAL_JETS_FRAME_BLOCK_ONE_LE_TWO;
        beal_jets_frame_inst [`m:num`; `2`; h1; tg]
          BEAL_JETS_FRAME_BLOCK_MONO];
      beal_jets_frame_inst [`m:num`; `2`; h2; tg]
        BEAL_JETS_FRAME_BLOCK_MONO THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC BEAL_JETS_STRIP_LE_TRANS THEN EXISTS_TAC h1 THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  beal_jets_frame_inst [`m:num`; h1; h2] BEAL_JETS_FRAME_CAP_BLOCKS THEN
  DISCH_THEN SUBST1_TAC THEN
  (* the second term: the free part is supplied by G *)
  SUBGOAL_THEN
   (mk_eq(sup (sup xe `G:beal_probe`) `G:beal_probe`,sup xe `G:beal_probe`))
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_pc_probe_sup; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_comb(`beal_pc_probe_le:beal_probe->beal_probe->bool`,
                 [pull bfr `be:I->idx->idx`; `G:beal_probe`]))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o
      GEN_REWRITE_RULE I [beal_jets_frame_covers]) THEN
    CONJ_TAC THENL [probe_tac; ALL_TAC] THEN
    beal_jets_frame_inst
     [`m:num`; `1`; fr; `A - beal_spectral_flag_w fl / &2`]
     BEAL_JETS_FRAME_CEIL_BLOCK;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; xe;
    `G:beal_probe`; xe; pull bfr `be:I->idx->idx`]
   BEAL_PC_B_PROBE_DEFECT_MONO) THEN
  ASM_REWRITE_TAC[BEAL_PC_PROBE_LE_REFL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN probe_tac; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `si:beal_sector`; `Y:I->(idx)group`; xg; bex; bfr;
    `be:I->idx->idx`] BEAL_PC_B_PROBE_DEFECT_PULL_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONJ_TAC THEN probe_tac; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PC_B_PROBE_DEFECT_OF_GE; BEAL_JETS_FRAME_BLOCK_MONO; BEAL_JETS_FRAME_CAP_BLOCK;
    beal_pc_b_probe_defect]);;

let BEAL_JETS_FRAME_SAVINGS = prove
 (`!(L:beal_series) k emb s v (P:beal_prism_cx)
    b tt (Y:I->(idx)group) al be si D (m:num) (cl:beal_clearing) de A U H B
    G.
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_pc_series L /\
        beal_jets_budget (tr_arith_fin_place_res_prime k v) b /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_pc_b_probe L si Y G /\
        beal_jets_clearing k emb s v P m cl /\
        beal_jets_design (tr_arith_fin_place_res_prime k v) b D m (beal_spectral_input_flag s v) A U
          (beal_jets_clearing_big_z cl) H B de /\
        m <= beal_jets_budget_shifts b /\
        beal_jets_frame_covers L tt Y si al G
          (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
        beal_pc_probe_le
          (beal_jets_frame_block L P b tt si m 2
             (beal_jets_strip_tilt (beal_jets_design_g de) B))
          (beal_jets_frame_envelope L k P b tt m cl si (beal_jets_design_g de))
        ==> beal_pc_b_probe_defect L si Y
              (beal_jets_frame_requests L k P b tt Y al be si s v D m U) G <=
            (beal_pc_b_probe_cap L si (\i. ring_additive_group (beal_jets_frame_x tt i))
               (beal_jets_frame_envelope L k P b tt m cl si
                  (beal_jets_design_g de)) -
             &(extension_degree (subfield_generated k {},k) I) *
             (beal_jets_strip_area (beal_jets_design_h1 de) +
              beal_jets_strip_area (beal_jets_design_h2 de))) +
            &(extension_degree (subfield_generated k {},k) I) *
            (beal_jets_strip_area (beal_jets_design_extra de) -
             beal_jets_strip_area (beal_jets_design_free de))`,
  let cx = inst [`:complex`,`:K`] in
  let embt = `emb:(complex->bool)->complex->real` in
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
     let rq = el 3 (snd(strip_comb(lhand w)))
     and en = find_term (fun t ->
       let hd,a = strip_comb t in
       is_const hd && fst(dest_const hd) = "beal_jets_frame_envelope" &&
       length a = 9) w in
     MP_TAC(ISPECL
      [`L:beal_series`; `k:complex ring`;
       `tr_arith_fin_place_res_prime (k:complex ring) v`;
       `(emb:(complex->bool)->complex->real) v`; cx `P:beal_prism`;
       `b:beal_budget`; cx `tt:beal_frame`; `si:beal_sector`;
       `Y:I->(idx)group`; `be:I->idx->idx`; `m:num`; `de:beal_design`;
       `beal_spectral_input_flag s v`; `A:real`; `U:real`;
       `beal_jets_clearing_big_z (cl:beal_clearing)`; `H:real`; `B:real`;
       `D:beal_band`; `G:beal_probe`;
       cx `beal_jets_frame_common (P:beal_prism) (tt:beal_frame)
             (al:I->idx->idx) be m (cl:beal_clearing)`;
       rq; en] BEAL_JB_SAVINGS_SAVINGS_FRAME)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_DESIGN_G) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FRAME_COMMON];
    ASM_SIMP_TAC[BEAL_JETS_FRAME_REQUESTS];
    ASM_SIMP_TAC[BEAL_JETS_FRAME_ENVELOPE];
    ASM_SIMP_TAC[BEAL_JETS_FRAME_CLEARED];
    ASM_SIMP_TAC[BEAL_JETS_FRAME_SHORTER_PULL]]);;

(* ------------------------------------------------------------------------- *)
(* Net tile price.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Price of the slot requests after flag taps, for one frequency band        *)
let beal_jets_remainder = new_definition
 `beal_jets_remainder (k:complex ring) (s:beal_input) (v:complex->bool)
                      (A:real) (U:real) (D:beal_band) =
    &(extension_degree (subfield_generated k {},k) I) *
    (&2 * (U - A) * beal_band_len D -
     beal_spectral_flag_psi (beal_spectral_input_flag s v) D -
     &2 * beal_spectral_input_delta k s v * beal_band_width D) +
    &2 * lib_rlog (tr_arith_fin_place_abv k v (ring_of_int k (number_field_discriminant k))) *
    beal_band_width D`;;

(* The net prices of the tiles of a fold of the band bi add up to its price *)
let BEAL_JETS_SUM_REMAINDER = prove
 (`!k s v bi ff A U.
        number_field k /\ v IN tr_arith_fin_place k /\
        beal_jets_fold (tr_arith_fin_place_res_prime k v) bi ff
        ==> sum (beal_jets_fold_parts ff)
                (\D. sum (beal_jets_fold_shifts ff D)
                         (\m. beal_jets_remainder k s v A U
                                (beal_jets_tile (tr_arith_fin_place_res_prime k v) D m))) =
            beal_jets_remainder k s v A U bi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime (tr_arith_fin_place_res_prime (k:complex ring) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_ARITH_FIN_PLACE_RES_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_jets_remainder] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_SUB; SUM_LMUL] THEN
  ASM_SMT_TAC[BEAL_JETS_FOLD_SUM_LEN; BEAL_JETS_FOLD_SUM_WIDTH; BEAL_JETS_FOLD_SUM_PSI]);;

(* Condition for a budget, uniformly in the frame (the types A, I of the     *)
(* series are phantom arguments)                                             *)
let beal_jets_priced = new_definition
 `beal_jets_priced (aty:A->bool) (ity:I->bool) (k:complex ring)
                   (emb:(complex->bool)->complex->real) (s:beal_input)
                   (v:complex->bool)
                   (P:beal_prism_cx)
                   (b:beal_budget) (A:real) (U:real) (D:beal_band) (m:num) <=>
    !(L:beal_series) tt si (Y:I->(idx)group) al be G.
        beal_pc_series L /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_pc_b_probe L si Y G /\
        beal_jets_frame_covers L tt Y si al G
          (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)
        ==> beal_pc_b_probe_defect L si Y
              (beal_jets_frame_requests L k P b tt Y al be si s v D m U) G <=
            beal_jets_remainder k s v A U
              (beal_jets_tile (tr_arith_fin_place_res_prime k v) D m)`;;

(* beal_jets_priced, unfolded *)
let BEAL_JETS_PRICED_DEFECT = prove
 (`!k emb s v (P:beal_prism_cx)
    b A U D (m:num) (L:beal_series) tt si (Y:I->(idx)group) al be G.
        beal_jets_priced (:A) (:I) k emb s v P b A U D m /\
        beal_pc_series L /\
        beal_jets_frame L k (tr_arith_fin_place_res_prime k v) (emb v) P b tt /\
        beal_pc_groups Y /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (al i)) /\
        (!i. group_homomorphism
               (Y i,ring_additive_group (beal_jets_frame_x tt i)) (be i)) /\
        beal_pc_b_probe L si Y G /\
        beal_jets_frame_covers L tt Y si al G
          (A + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
        beal_jets_frame_covers L tt Y si be G
          (A - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)
        ==> beal_pc_b_probe_defect L si Y
              (beal_jets_frame_requests L k P b tt Y al be si s v D m U) G <=
            beal_jets_remainder k s v A U
              (beal_jets_tile (tr_arith_fin_place_res_prime k v) D m)`,
  ASM_SMT_TAC[beal_jets_priced]);;

let BEAL_JETS_EVENTUALLY_PRICED = prove
 (`!k emb s v (P:beal_prism_cx)
    A D (m:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P /\
        beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <= A
        ==> eventually
             (\U. eventually
                   (\b. beal_jets_priced (:A) (:I) k emb s v P b A U D m)
                   (beal_jets_ample (tr_arith_fin_place_res_prime k v)))
             at_posinfinity`,
  let cx = inst [`:complex`,`:K`] in
  let pv = `tr_arith_fin_place_res_prime (k:complex ring) v`
  and embt = `emb:(complex->bool)->complex->real` in
  let args =
   [`k:complex ring`; embt; `s:beal_input`; `v:complex->bool`;
    cx `P:beal_prism`; `m:num`] in
  REPEAT STRIP_TAC THEN BEAL_JB_SAVINGS_CONTEXT_TAC THEN
  (* the clearing, the constants H of BEAL_JETS_CLEARING_DISCOUNT and B of *)
  (* BEAL_JETS_CLEARING_CONTAINS *)
  MP_TAC(ISPECL args BEAL_JETS_CLEARING_EXISTS_CLEARING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cl:beal_clearing`) THEN
  MP_TAC(ISPECL (args @ [`cl:beal_clearing`]) BEAL_JETS_CLEARING_DISCOUNT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:real` (LABEL_TAC "discount")) THEN
  MP_TAC(ISPECL (args @ [`cl:beal_clearing`]) BEAL_JETS_CLEARING_CONTAINS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "contains"))) THEN
  (* BEAL_JETS_DESIGN_EVENTUALLY at the flag of the input and the Z of the *)
  (* clearing *)
  MP_TAC(ISPECL
   [pv; `D:beal_band`; `m:num`; `beal_spectral_input_flag s v`; `A:real`;
    `beal_jets_clearing_big_z (cl:beal_clearing)`; `H:real`; `B:real`]
   BEAL_JETS_DESIGN_EVENTUALLY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_CLEARING_NONNEG; BEAL_JETS_CLEARING_SHIFT];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `U:real` THEN REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (X_CHOOSE_THEN `m':num`
   (X_CHOOSE_THEN `n:num` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`E:real`; `MAX m' m`; `n:num`] THEN
  X_GEN_TAC `b:beal_budget` THEN
  REWRITE_TAC[ARITH_RULE
   `MAX (a:num) b <= c <=> a <= c /\ b <= c`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:beal_budget`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `de:beal_design`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_DESIGN_G) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_DESIGN_HIGH) THEN
  (* the pricing: BEAL_JETS_FRAME_SAVINGS with BEAL_JETS_CLEARING_CONTAINS, *)
  (* then BEAL_JETS_CLEARING_DISCOUNT and the net identity *)
  REWRITE_TAC[beal_jets_priced] THEN REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
     let rq = el 3 (snd(strip_comb(lhand w))) in
     let ra = snd(strip_comb rq) in
     let ll = el 0 ra and pp = el 2 ra and tt = el 4 ra in
     MP_TAC(ISPECL
      [ll; `k:complex ring`; embt; `s:beal_input`; `v:complex->bool`; pp;
       `b:beal_budget`; tt; `Y:I->(idx)group`; `al:I->idx->idx`;
       `be:I->idx->idx`; `si:beal_sector`; `D:beal_band`; `m:num`;
       `cl:beal_clearing`; `de:beal_design`; `A:real`; `U:real`; `H:real`;
       `B:real`; `G:beal_probe`] BEAL_JETS_FRAME_SAVINGS) THEN
     ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
      [USE_THEN "contains" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     USE_THEN "discount" (MP_TAC o SPECL
      [ll; `b:beal_budget`; tt; `si:beal_sector`; `beal_jets_design_g de`;
       `D:beal_band`])) THEN
  REMOVE_THEN "discount" (K ALL_TAC) THEN
  REMOVE_THEN "contains" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JETS_DESIGN_NET) THEN
  REWRITE_TAC[beal_jets_remainder; beal_jets_tile] THEN
  ASM_SIMP_TAC[BEAL_BAND_LEN_SCALE; BEAL_BAND_WIDTH_SCALE;
               BEAL_JETS_FACTOR_POS] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `( * ) (&(extension_degree (subfield_generated (k:complex ring) {},k)
                              I))`) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
