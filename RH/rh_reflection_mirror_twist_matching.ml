(* ========================================================================= *)
(* Pairing word choices through a permutation. The payload of a twisted      *)
(* wire is a permutation of lanes between its ends; fixed linear maps from   *)
(* each side produce controlled vectors at both ends, and the word choices   *)
(* at the two sides are independent. Two independent systems of blocks of    *)
(* controlled vectors of one word type come from a twist of the wire of      *)
(* dimension twice the vector dimension                                      *)
(* (RH_REFLECTION_MIRROR_TWIST_SYSTEMS).                                     *)
(*                                                                           *)
(*   rh_reflection_mirror_twist_span_wire k S D   the span wire              *)
(*   RH_REFLECTION_MIRROR_TWIST_SYSTEMS           the two systems of blocks  *)
(*                                                from a twist of the wire   *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_mirror_twist_controlled.ml and           *)
(* RH/rh_reflection_mirror_twist_form.ml.                                    *)
(* - The span wire is the raw wire tr_schanuel_tensor_price_raw_edge k       *)
(*   (rh_reflection_mirror_page1 rh_reflection_mirror_tip)                   *)
(*   (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) D (a raw        *)
(*   pair), D a finite alphabet of idx; the doubled alphabet is ixsum X X.   *)
(* - RH_REFLECTION_MIRROR_TWIST_SYSTEMS: the field is finite, FINITE         *)
(*   (ring_carrier k), and the tip is not in S,                              *)
(*   ~(rh_reflection_mirror_tip IN S). The existential cannot quantify       *)
(*   over a type of blocks: the blocks are a finite nonempty set As of the   *)
(*   HOL type idx->idx->A (in the proof the matrices                         *)
(*   rh_reflection_mirror_twist_matching_mats k X). The lanes are            *)
(*   As CROSS {j | j < n}, the tags the codes                                *)
(*   ixprod (ixpi As (\a. W)) (ixpi As (\a. W)) with W the words of type     *)
(*   tt, and the family of permutations of the lanes is pm, with pm c        *)
(*   permuting the lanes for every tag c. Restriction and powers of          *)
(*   objects are tr_schanuel_tensor_price_obj_res and                        *)
(*   tr_schanuel_tensor_price_obj_pow; the number of blocks is CARD As.      *)
(* - Auxiliary lemmas: RH_REFLECTION_MIRROR_TWIST_MATCHING_CONTRACT_PACKET,  *)
(*   _MATCH_CV (general block form: any tags Cs, lanes Ns, word maps w,      *)
(*   lane permutations pm and contraction maps l, r) and _LANE_PAIRING;      *)
(*   further _SUM_IXSUM, _CONTRACT, _PULL, _PACKET (the packet of the span   *)
(*   wire is the product of the lane deltas), _WIRE_FMT, _DIAG, _SUM_BIJ,    *)
(*   _PLACED_FMT, _PLACED_REL, _POW_TWO, _LETTER_IN, _WORD_TYPE, _WORD_PERM  *)
(*   (two words of one type differ by a permutation of the positions),       *)
(*   _MATS, _FLIP, _CASE_IN. Auxiliary definitions:                          *)
(*   rh_reflection_mirror_twist_matching_mats k X, the matrices on X with    *)
(*   entries in the carrier and 0 off X, and                                 *)
(*   rh_reflection_mirror_twist_matching_flip k X c a, the matrix c - a on   *)
(*   X.                                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_controlled.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_reflection_mirror_twist_span_wire = new_definition
 `rh_reflection_mirror_twist_span_wire (k:A ring) (S:real^2->bool)
                                       (D:idx->bool) =
    tr_schanuel_tensor_price_raw_edge k
      (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
      (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) D`;;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_SUM_IXSUM = prove
 (`!(k:A ring) X Y (f:idx->A).
        FINITE X /\ FINITE Y
        ==> ring_sum k (ixsum X Y) f =
            ring_add k (ring_sum k X (\x. f (ixinl x)))
                       (ring_sum k Y (\y. f (ixinr y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ; RING_SUM_IMAGE; o_DEF]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_CONTRACT = prove
 (`!(k:A ring) X (a:idx->idx->A) (b:idx->idx->A) x y.
        FINITE X /\ x IN X /\ y IN X /\
        (!x y. x IN X /\ y IN X
               ==> a x y IN ring_carrier k /\ b x y IN ring_carrier k)
        ==> ring_sum k (ixsum X X)
              (\d. ring_mul k
                     (ixcase (\x'. if x' = x then ring_1 k else ring_0 k)
                             (\y'. a x y') d)
                     (ixcase (\x'. b x' y)
                             (\y'. if y' = y then ring_1 k else ring_0 k) d)) =
            ring_add k (b x y) (a x y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_SUM_IXSUM; TR_BASIC_IXCASE] THEN
  BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k X (\x'. if x' = x then (b:idx->idx->A) x y else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]];
    TRANS_TAC EQ_TRANS
     `ring_sum k X (\y'. if y' = y then (a:idx->idx->A) x y else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_PULL = prove
 (`!(S:real^2->bool) (D:idx->bool) (Ns:N->bool) (sg:N->N) z n.
        ~(rh_reflection_mirror_tip IN S) /\ FINITE D /\ FINITE Ns /\
        sg permutes Ns /\ z IN ixpi Ns (\n. ixprod D D) /\ n IN Ns
        ==> ixapp Ns (rh_reflection_mirror_twist_pull_lanes
               (tr_tensor_layout_wire
                  (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
                  (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) D)
               Ns (rh_reflection_mirror_twist_action sg) z) n =
            ixpair (ixfst (ixapp Ns z n)) (ixsnd (ixapp Ns z (sg n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!s. rh_reflection_mirror_twist_action (sg:N->N) s permutes Ns`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:N. m IN Ns ==> ixapp Ns z m IN ixprod D D` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_tensor_layout_wire (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
       (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) (D:idx->bool)`;
    `Ns:N->bool`; `rh_reflection_mirror_twist_action (sg:N->N)`; `z:idx`;
    `\n:N. ixpair (ixfst (ixapp Ns z n)) (ixsnd (ixapp Ns z ((sg:N->N) n)))`]
   RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; tr_tensor_layout_wire;
               TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; PERMUTES_IN_IMAGE] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE1; RH_REFLECTION_MIRROR_TWIST_ACTION_PAGE2;
    TR_BASIC_IXAPP_IXFUN; PERMUTES_IN_IMAGE]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_PACKET = prove
 (`!(k:A ring) (S:real^2->bool) (D:idx->bool) (Ns:N->bool) (sg:N->N) z.
        ~(rh_reflection_mirror_tip IN S) /\ FINITE D /\ FINITE Ns /\
        sg permutes Ns /\ z IN ixpi Ns (\n. ixprod D D)
        ==> rh_reflection_mirror_twist_packet k
              (rh_reflection_mirror_twist_span_wire k S D) Ns sg z =
            ring_product k Ns
              (\n. if ixfst (ixapp Ns z n) = ixsnd (ixapp Ns z (sg n))
                   then ring_1 k else ring_0 k)`,
  ASM_SIMP_TAC[rh_reflection_mirror_twist_packet; rh_reflection_mirror_twist_span_wire;
    tr_schanuel_tensor_price_raw_edge; rh_reflection_mirror_twist_shuffle;
      RH_REFLECTION_MIRROR_TWIST_MATCHING_PULL; tr_tensor_wire; TR_BASIC_IXPAIR]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_WIRE_FMT = prove
 (`!(a:S) b D.
        FINITE D ==> tr_tensor_layout_fmt (tr_tensor_layout_wire a b D) = ixprod D D`,
  SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_DIAG = prove
 (`!(k:A ring) D (g:idx->idx->A).
        FINITE D /\ (!x y. x IN D /\ y IN D ==> g x y IN ring_carrier k)
        ==> ring_sum k (ixprod D D)
              (\q. ring_mul k (tr_tensor_wire k q) (g (ixfst q) (ixsnd q))) =
            ring_sum k D (\d. g d d)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (IMAGE (\d. ixpair d d) D)
      (\q. ring_mul k (tr_tensor_wire k q) ((g:idx->idx->A) (ixfst q) (ixsnd q)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TR_BASIC_IXPAIR_IN_IXPROD; IMP_CONJ;
      TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[IN_IMAGE; TR_BASIC_IXPAIR; tr_tensor_wire; RING_MUL_LZERO];
    ASM_SMT_TAC[RING_SUM_IMAGE; TR_BASIC_IXPAIR; RING_SUM_EQ; o_THM; tr_tensor_wire;
      RING_MUL_LID]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_SUM_BIJ = prove
 (`!(k:A ring) (f:B->B) s (g:B->A).
        BIJ f s s ==> ring_sum k s g = ring_sum k s (\x. g (f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x IN s /\ y IN s /\ (f:B->B) x = f y ==> x = y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `BIJ (f:B->B) s s` THEN REWRITE_TAC[BIJ; INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum k s (g:B->A) = ring_sum k (IMAGE (f:B->B) s) g`
  SUBST1_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `BIJ (f:B->B) s s` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_CONTRACT_PACKET = prove
 (`!(k:A ring) (S:real^2->bool) (D:idx->bool) (Ns:N->bool) (sg:N->N)
    (l:N->idx->A) (r:N->idx->A).
        ~(rh_reflection_mirror_tip IN S) /\ FINITE D /\ FINITE Ns /\
        sg permutes Ns /\
        (!n d. n IN Ns /\ d IN D
               ==> l n d IN ring_carrier k /\ r n d IN ring_carrier k)
        ==> ring_sum k (ixpi Ns (\n. ixprod D D))
              (\z. ring_mul k
                     (rh_reflection_mirror_twist_packet k
                        (rh_reflection_mirror_twist_span_wire k S D) Ns sg z)
                     (ring_product k Ns
                        (\n. ring_mul k (l n (ixfst (ixapp Ns z n)))
                                        (r n (ixsnd (ixapp Ns z n)))))) =
            ring_product k Ns
              (\n. ring_sum k D (\d. ring_mul k (l n d) (r (sg n) d)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m:N. m IN Ns ==> (sg:N->N) m IN Ns` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k Ns
      (\n. ring_sum k (ixprod D D)
             (\q. ring_mul k (tr_tensor_wire k q)
                    (ring_mul k ((l:N->idx->A) n (ixfst q))
                                ((r:N->idx->A) ((sg:N->N) n) (ixsnd q)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `n:N` THEN DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_REFLECTION_MIRROR_TWIST_MATCHING_DIAG o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; tr_tensor_wire; RING_MUL; TR_TENSOR_LAYOUT_COND_01;
     TR_BASIC_IXPROD_FST_SND];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `!s. rh_reflection_mirror_twist_action (sg:N->N) s permutes Ns`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_FORM_ACTION_PERMUTES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_tensor_layout_wire (rh_reflection_mirror_page1 rh_reflection_mirror_tip)
       (rh_reflection_mirror_page2 S rh_reflection_mirror_tip) (D:idx->bool)`;
    `Ns:N->bool`; `rh_reflection_mirror_twist_action (sg:N->N)`]
   RH_REFLECTION_MIRROR_TWIST_PULL_EQUIV) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA;
               RH_REFLECTION_MIRROR_TWIST_MATCHING_WIRE_FMT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV
    [MATCH_MP RH_REFLECTION_MIRROR_TWIST_MATCHING_SUM_BIJ th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `!m:N. m IN Ns ==> ixfst (ixapp Ns z m) IN D /\ ixsnd (ixapp Ns z m) IN D`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k Ns
      (\n. ring_mul k
             (if ixfst (ixapp Ns z n) = ixsnd (ixapp Ns z ((sg:N->N) n))
              then ring_1 k else ring_0 k)
             (ring_mul k ((l:N->idx->A) n (ixfst (ixapp Ns z n)))
                         ((r:N->idx->A) (sg n) (ixsnd (ixapp Ns z (sg n))))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_PACKET] THEN
    SUBGOAL_THEN
     `!n:N. n IN Ns
            ==> (l:N->idx->A) n (ixfst (ixapp Ns z n)) IN ring_carrier k /\
                (r:N->idx->A) n (ixsnd (ixapp Ns z n)) IN ring_carrier k /\
                r ((sg:N->N) n) (ixsnd (ixapp Ns z (sg n))) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; TR_TENSOR_LAYOUT_COND_01;
                 RING_MUL] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PERM_LEMMA];
    ASM_SMT_TAC[RING_PRODUCT_EQ; RH_REFLECTION_MIRROR_TWIST_MATCHING_PULL; tr_tensor_wire;
      TR_BASIC_IXPAIR]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_PLACED_FMT = prove
 (`!(k:A ring) (S:real^2->bool) D (Ns:N->bool).
        FINITE D /\ FINITE Ns
        ==> tr_tensor_layout_fmt
              (rh_reflection_mirror_twist_placed
                 (rh_reflection_mirror_twist_span_wire k S D) Ns) =
            ixpi Ns (\n. ixprod D D)`,
  SIMP_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_span_wire;
           tr_schanuel_tensor_price_raw_edge; TR_TENSOR_LAYOUT_REL_MAP;
           RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA;
           RH_REFLECTION_MIRROR_TWIST_MATCHING_WIRE_FMT]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_PLACED_REL = prove
 (`!(k:A ring) (S:real^2->bool) D (Ns:N->bool) p1 p2.
        ~(rh_reflection_mirror_tip IN S) /\ FINITE D /\ FINITE Ns /\
        tr_tensor_layout_rel
          (rh_reflection_mirror_twist_placed
             (rh_reflection_mirror_twist_span_wire k S D) Ns)
          rh_reflection_mirror_tip p1 p2
        ==> !n. n IN Ns
                ==> ixfst (ixapp Ns p1 n) = ixfst (ixapp Ns p2 n) /\
                    ixsnd (ixapp Ns p1 n) = ixsnd (ixapp Ns p2 n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_placed; rh_reflection_mirror_twist_span_wire;
              tr_schanuel_tensor_price_raw_edge; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_FOLD_PAGE1; RH_REFLECTION_MIRROR_FOLD_PAGE2;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_POW_TWO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x 2 =
            tr_schanuel_tensor_price_obj_mul k x x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_MATCH_CV = prove
 (`!(k:A ring) (S:real^2->bool) (D:idx->bool) (Is:idx->bool) (X:idx->bool)
    (v:idx->idx->A) (Cs:idx->bool) (Ns:N->bool) (w:idx->N->idx)
    (pm:idx->N->N) (l:N->idx->idx->A) (r:N->idx->idx->A).
        field k /\ FINITE S /\ ~(S = {}) /\ ~(rh_reflection_mirror_tip IN S) /\
        FINITE D /\ FINITE Is /\ FINITE X /\ FINITE Cs /\ FINITE Ns /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        (!c n. c IN Cs /\ n IN Ns ==> w c n IN Is) /\
        (!c. c IN ixprod Cs Cs ==> pm c permutes Ns) /\
        (!n x d. n IN Ns /\ x IN X /\ d IN D
                 ==> l n x d IN ring_carrier k /\ r n x d IN ring_carrier k) /\
        (!c n x y. c IN ixprod Cs Cs /\ n IN Ns /\ x IN X /\ y IN X
                   ==> ring_sum k D (\d. ring_mul k (l n x d) (r (pm c n) y d)) =
                       ring_mul k (v (w (ixfst c) n) x) (v (w (ixsnd c) (pm c n)) y))
        ==> tr_schanuel_tensor_price_obj_res k
              (rh_reflection_mirror_twist_twist k S Ns (ixprod Cs Cs) pm
                 (rh_reflection_mirror_twist_span_wire k S D))
              (tr_schanuel_tensor_price_obj_pow k
                 (rh_reflection_mirror_twist_cv k S Cs (ixpi Ns (\n. X))
                    (rh_reflection_mirror_twist_expand k Ns v w)) 2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_POW_TWO;
    RH_REFLECTION_MIRROR_TWIST_CONTROLLED_CV_IN; rh_reflection_mirror_twist_cv;
    GSYM RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_PROD; rh_reflection_mirror_twist_expand; tr_tensor_tpi;
    RING_PRODUCT; rh_reflection_mirror_twist_twist] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_RES THEN
  EXISTS_TAC
   `\q. ring_product k (Ns:N->bool)
          (\n. ring_mul k
                 ((l:N->idx->idx->A) n (ixapp Ns (ixfst (ixsnd q)) n)
                    (ixfst (ixapp Ns (ixfst q) n)))
                 ((r:N->idx->idx->A) n (ixapp Ns (ixsnd (ixsnd q)) n)
                    (ixsnd (ixapp Ns (ixfst q) n))))` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; RH_REFLECTION_MIRROR_TWIST_MATCHING_PLACED_FMT;
               TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPI;
               RH_REFLECTION_MIRROR_TWIST_FORM_PACKET_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_tmul; RING_MUL;
      RING_PRODUCT];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `rh_reflection_mirror_tip` THEN
      ASM_SMT_TAC[RING_PRODUCT; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD;
        TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPI;
        RH_REFLECTION_MIRROR_TWIST_MATCHING_PLACED_REL; RING_PRODUCT_EQ];
    MAP_EVERY X_GEN_TAC [`c:idx`; `y:idx`] THEN STRIP_TAC THEN
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND o
        check ((=) `ixprod (ixpi (Ns:N->bool) (\n. X)) (ixpi Ns (\n. X))` o rand o concl)) THEN
      SUBGOAL_THEN `!n:N. n IN Ns ==> (pm:idx->N->N) c n IN Ns` ASSUME_TAC THENL
       [ASM_SIMP_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `S:real^2->bool`; `D:idx->bool`; `Ns:N->bool`;
         `(pm:idx->N->N) c`;
         `\n:N d. (l:N->idx->idx->A) n (ixapp Ns (ixfst y) n) d`;
         `\n:N d. (r:N->idx->idx->A) n (ixapp Ns (ixsnd y) n) d`]
        RH_REFLECTION_MIRROR_TWIST_MATCHING_CONTRACT_PACKET)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
        DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
       `ring_product k (Ns:N->bool)
          (\n. ring_mul k ((v:idx->idx->A) ((w:idx->N->idx) (ixfst c) n) (ixapp Ns (ixfst y) n))
                          (v (w (ixsnd c) ((pm:idx->N->N) c n)) (ixapp Ns (ixsnd y) (pm c n))))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        ASM_SMT_TAC[RING_PRODUCT_EQ; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]] THEN
      SUBGOAL_THEN `!c n. c IN Cs /\ n IN Ns ==> (v:idx->idx->A) ((w:idx->N->idx) c n)
                      (ixapp Ns (ixfst y) n) IN ring_carrier k /\
                      v (w c n) (ixapp Ns (ixsnd y) n) IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_MUL; TR_BASIC_IXPROD_FST_SND] THEN
      MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(pm:idx->N->N) c`; `Ns:N->bool`;
                       `\m:N. (v:idx->idx->A) ((w:idx->N->idx) (ixsnd c) m)
                                 (ixapp Ns (ixsnd y) m)`]
          RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PERM_LEMMA)) THEN
      ASM_SIMP_TAC[tr_tensor_tmul]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN = prove
 (`!(Is:idx->bool) n tt x j.
        x IN rh_reflection_mirror_twist_words_of Is n tt /\ j < n
        ==> ixapp {j:num | j < n} x j IN Is`,
  REWRITE_TAC[rh_reflection_mirror_twist_words_of; IN_ELIM_THM; ixpow] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; FINITE_NUMSEG_LT]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_WORD_TYPE = prove
 (`!(Is:idx->bool) n tt x y.
        x IN rh_reflection_mirror_twist_words_of Is n tt /\
        y IN rh_reflection_mirror_twist_words_of Is n tt
        ==> tr_tensor_word_type n (\j. ixapp {j:num | j < n} x j) =
            tr_tensor_word_type n (\j. ixapp {j:num | j < n} y j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:idx` THEN
  ASM_CASES_TAC `(i:idx) IN Is` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_reflection_mirror_twist_words_of; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN
   `{j | j < n /\ ixapp {j:num | j < n} x j = i} = {} /\
    {j | j < n /\ ixapp {j:num | j < n} y j = i} = {}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN];
    REFL_TAC]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_WORD_PERM = prove
 (`!(Is:idx->bool) n tt x y.
        x IN rh_reflection_mirror_twist_words_of Is n tt /\
        y IN rh_reflection_mirror_twist_words_of Is n tt
        ==> ?e. (!j. j < n ==> e j < n) /\
                (!i j. i < n /\ j < n ==> (e i = e j <=> i = j)) /\
                (!j. j < n ==> ixapp {j:num | j < n} y (e j) =
                               ixapp {j:num | j < n} x j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `\j. ixapp {j:num | j < n} x j`;
                 `\j. ixapp {j:num | j < n} y j`] TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_WORD_TYPE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BIJ; INJ]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_LANE_PAIRING = prove
 (`!(As:B->bool) (n:num) (Is:idx->bool) tt (fl:idx->B->B) (left:B->idx)
    (right:B->idx).
        FINITE As /\ ~(rh_reflection_mirror_twist_words_of Is n tt = {}) /\
        (!i a. i IN Is /\ a IN As ==> fl i a IN As /\ fl i (fl i a) = a) /\
        (!a. a IN As
             ==> left a IN rh_reflection_mirror_twist_words_of Is n tt /\
                 right a IN rh_reflection_mirror_twist_words_of Is n tt)
        ==> ?sg. sg permutes (As CROSS {j:num | j < n}) /\
                 !a j. a IN As /\ j < n
                       ==> ixapp {j:num | j < n} (right (FST (sg (a,j))))
                             (SND (sg (a,j))) =
                           ixapp {j:num | j < n} (left a) j /\
                           FST (sg (a,j)) = fl (ixapp {j:num | j < n} (left a) j) a`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `w0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `?lw rw. !x. x IN rh_reflection_mirror_twist_words_of Is n tt
                ==> ((!j. j < n ==> lw x j < n) /\
                     (!i j. i < n /\ j < n ==> (lw x i = lw x j <=> i = j)) /\
                     (!j. j < n ==> ixapp {j:num | j < n} w0 (lw x j) =
                                    ixapp {j:num | j < n} x j)) /\
                    ((!j. j < n ==> rw x j < n) /\
                     (!i j. i < n /\ j < n ==> (rw x i = rw x j <=> i = j)) /\
                     (!j. j < n ==> ixapp {j:num | j < n} x (rw x j) =
                                    ixapp {j:num | j < n} w0 j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM; RIGHT_EXISTS_AND_THM;
      RH_REFLECTION_MIRROR_TWIST_MATCHING_WORD_PERM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a j. a IN As /\ j < n
          ==> (left:B->idx) a IN rh_reflection_mirror_twist_words_of Is n tt /\
              ixapp {j:num | j < n} (left a) j IN Is /\
              (fl:idx->B->B) (ixapp {j:num | j < n} (left a) j) a IN As /\
              (right:B->idx) (fl (ixapp {j:num | j < n} (left a) j) a) IN
                rh_reflection_mirror_twist_words_of Is n tt /\
              (lw:idx->num->num) (left a) j < n /\
              ixapp {j:num | j < n} w0 (lw (left a) j) =
              ixapp {j:num | j < n} (left a) j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(left:B->idx) a IN rh_reflection_mirror_twist_words_of Is n tt`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:B#num. if z IN As CROSS {j:num | j < n}
              then ((fl:idx->B->B)
                      (ixapp {j:num | j < n} ((left:B->idx) (FST z)) (SND z))
                      (FST z),
                    (rw:idx->num->num)
                      ((right:B->idx)
                         (fl (ixapp {j:num | j < n} (left (FST z)) (SND z))
                             (FST z)))
                      ((lw:idx->num->num) (left (FST z)) (SND z)))
              else z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_INJECTIVE_RESTRICT THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[IN_CROSS]]);;

let rh_reflection_mirror_twist_matching_mats = new_definition
 `rh_reflection_mirror_twist_matching_mats (k:A ring) (X:idx->bool) =
    {a:idx->idx->A | (!x y. x IN X /\ y IN X ==> a x y IN ring_carrier k) /\
                     (!x y. ~(x IN X /\ y IN X) ==> a x y = ring_0 k)}`;;

let rh_reflection_mirror_twist_matching_flip = new_definition
 `rh_reflection_mirror_twist_matching_flip (k:A ring) (X:idx->bool)
                                           (c:idx->idx->A) (a:idx->idx->A) =
    \x y. if x IN X /\ y IN X then ring_sub k (c x y) (a x y) else ring_0 k`;;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_MATS = prove
 (`!(k:A ring) X.
        FINITE (ring_carrier k) /\ FINITE X
        ==> FINITE (rh_reflection_mirror_twist_matching_mats k X) /\
            ~(rh_reflection_mirror_twist_matching_mats k X = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{a:idx->idx->A |
         (!x. x IN X
              ==> a x IN {b:idx->A | (!y. y IN X ==> b y IN ring_carrier k) /\
                                     (!y. ~(y IN X) ==> b y = ring_0 k)}) /\
         (!x. ~(x IN X) ==> a x = (\y. ring_0 k))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_SMT_TAC[FINITE_FUNSPACE];
      REWRITE_TAC[rh_reflection_mirror_twist_matching_mats; SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; rh_reflection_mirror_twist_matching_mats;
                IN_ELIM_THM] THEN
    EXISTS_TAC `\x:idx y:idx. ring_0 k:A` THEN REWRITE_TAC[RING_0]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_FLIP = prove
 (`!(k:A ring) X (c:idx->idx->A) a.
        (!x y. x IN X /\ y IN X ==> c x y IN ring_carrier k) /\
        a IN rh_reflection_mirror_twist_matching_mats k X
        ==> rh_reflection_mirror_twist_matching_flip k X c a IN
              rh_reflection_mirror_twist_matching_mats k X /\
            rh_reflection_mirror_twist_matching_flip k X c
              (rh_reflection_mirror_twist_matching_flip k X c a) = a /\
            (!x y. x IN X /\ y IN X
                   ==> ring_add k (rh_reflection_mirror_twist_matching_flip k X c a x y)
                                  (a x y) = c x y)`,
  REWRITE_TAC[rh_reflection_mirror_twist_matching_mats;
              rh_reflection_mirror_twist_matching_flip; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB];
    ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`x:idx`; `y:idx`] THEN
    ASM_CASES_TAC `(x:idx) IN X /\ (y:idx) IN X` THEN
    ASM_SIMP_TAC[RING_RULE `ring_sub (r:A ring) c (ring_sub r c a) = a`];
    ASM_SIMP_TAC[RING_RULE `ring_add (r:A ring) (ring_sub r c a) a = c`]]);;

let RH_REFLECTION_MIRROR_TWIST_MATCHING_CASE_IN = prove
 (`!(k:A ring) X Y (f:idx->A) g d.
        (!x. x IN X ==> f x IN ring_carrier k) /\
        (!y. y IN Y ==> g y IN ring_carrier k) /\ d IN ixsum X Y
        ==> ixcase f g d IN ring_carrier k`,
  ASM_SMT_TAC[TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE]);;

let RH_REFLECTION_MIRROR_TWIST_SYSTEMS = prove
 (`!(k:A ring) (S:real^2->bool) (Is:idx->bool) (X:idx->bool) (v:idx->idx->A)
    (n:num) (tt:idx->num).
        field k /\ FINITE (ring_carrier k) /\ FINITE S /\ ~(S = {}) /\
        FINITE Is /\ FINITE X /\
        (!i x. i IN Is /\ x IN X ==> v i x IN ring_carrier k) /\
        ~(rh_reflection_mirror_tip IN S) /\
        ~(rh_reflection_mirror_twist_words_of Is n tt = {})
        ==> ?(As:(idx->idx->A)->bool)
             (pm:idx->(idx->idx->A)#num->(idx->idx->A)#num).
              FINITE As /\ ~(As = {}) /\
              (!c. c IN ixprod
                          (ixpi As (\a. rh_reflection_mirror_twist_words_of
                                          Is n tt))
                          (ixpi As (\a. rh_reflection_mirror_twist_words_of
                                          Is n tt))
                   ==> pm c permutes (As CROSS {j:num | j < n})) /\
              tr_schanuel_tensor_price_obj_res k
                (rh_reflection_mirror_twist_twist k S
                   (As CROSS {j:num | j < n})
                   (ixprod
                      (ixpi As (\a. rh_reflection_mirror_twist_words_of
                                      Is n tt))
                      (ixpi As (\a. rh_reflection_mirror_twist_words_of
                                      Is n tt)))
                   pm (rh_reflection_mirror_twist_span_wire k S (ixsum X X)))
                (tr_schanuel_tensor_price_obj_pow k
                   (tr_schanuel_tensor_price_obj_pow k
                      (rh_reflection_mirror_twist_cv_type k S Is X v n tt)
                      (CARD As))
                   2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_MATCHING_MATS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_reflection_mirror_twist_words_of Is n tt)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_reflection_mirror_twist_words_of; FINITE_RESTRICT; TR_BASIC_FINITE_IXPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x y. a IN rh_reflection_mirror_twist_matching_mats (k:A ring) X /\ x IN X /\ y IN X
            ==> a x y IN ring_carrier k`
  ASSUME_TAC THENL
   [SIMP_TAC[rh_reflection_mirror_twist_matching_mats; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `As = rh_reflection_mirror_twist_matching_mats (k:A ring) X` THEN
  SUBGOAL_THEN
   `!c a. c IN ixpi (As:(idx->idx->A)->bool)
                  (\a. rh_reflection_mirror_twist_words_of Is n tt) /\ a IN As
          ==> ixapp As c a IN rh_reflection_mirror_twist_words_of Is n tt`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pm:idx->(idx->idx->A)#num->(idx->idx->A)#num.
      !c. c IN ixprod (ixpi As (\a. rh_reflection_mirror_twist_words_of Is n tt))
                      (ixpi As (\a. rh_reflection_mirror_twist_words_of Is n tt))
          ==> pm c permutes (As CROSS {j:num | j < n}) /\
              !a j. a IN As /\ j < n
                    ==> ixapp {j:num | j < n} (ixapp As (ixsnd c) (FST (pm c (a,j))))
                          (SND (pm c (a,j))) =
                        ixapp {j:num | j < n} (ixapp As (ixfst c) a) j /\
                        FST (pm c (a,j)) =
                        rh_reflection_mirror_twist_matching_flip k X
                          (\x y. ring_mul k
                             ((v:idx->idx->A)
                                (ixapp {j:num | j < n} (ixapp As (ixfst c) a) j) x)
                             (v (ixapp {j:num | j < n} (ixapp As (ixfst c) a) j) y))
                          a`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`As:(idx->idx->A)->bool`; `n:num`; `Is:idx->bool`; `tt:idx->num`;
      `\i:idx. rh_reflection_mirror_twist_matching_flip (k:A ring) X
                 (\x y. ring_mul k ((v:idx->idx->A) i x) (v i y))`;
      `ixapp (As:(idx->idx->A)->bool) (ixfst c)`;
      `ixapp (As:(idx->idx->A)->bool) (ixsnd c)`]
      RH_REFLECTION_MIRROR_TWIST_MATCHING_LANE_PAIRING) THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_FLIP; RING_MUL; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  EXISTS_TAC `As:(idx->idx->A)->bool` THEN
  EXISTS_TAC `pm:idx->(idx->idx->A)#num->(idx->idx->A)#num` THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_cv_type; ixpow] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `Is:idx->bool`; `X:idx->bool`;
                 `v:idx->idx->A`; `rh_reflection_mirror_twist_words_of Is n tt`;
                 `{j:num | j < n}`; `As:(idx->idx->A)->bool`;
                 `\c j. ixapp {j:num | j < n} c j`]
    RH_REFLECTION_MIRROR_TWIST_CV_BLOCKS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_MATCHING_MATCH_CV THEN
  MAP_EVERY EXISTS_TAC
   [`Is:idx->bool`;
    `\(lane:(idx->idx->A)#num) (x:idx) (d:idx).
        ixcase (\x'. if x' = x then ring_1 k else ring_0 k:A) (\y'. FST lane x y') d`;
    `\(lane:(idx->idx->A)#num) (y:idx) (d:idx).
        ixcase (\x'. FST lane x' y) (\y'. if y' = y then ring_1 k else ring_0 k:A) d`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; FINITE_CROSS; FINITE_NUMSEG_LT; TR_BASIC_FINITE_IXPI] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                rh_reflection_mirror_twist_blocks_list] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_MATCHING_CASE_IN THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_COND_01];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:idx`; `a:idx->idx->A`; `j:num`; `x:idx`; `y:idx`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:idx` o
    check (fun th -> is_forall(concl th) &&
                     (try fst(dest_var(fst(dest_forall(concl th)))) = "c"
                      with Failure _ -> false) &&
                     can (find_term (fun t -> try fst(dest_var t) = "pm" with Failure _ -> false))
                         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:idx->idx->A`; `j:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rh_reflection_mirror_twist_blocks_list] THEN
  ABBREV_TAC `L = ixapp {j:num | j < n} (ixapp (As:(idx->idx->A)->bool) (ixfst c) a) j` THEN
  SUBGOAL_THEN `(L:idx) IN Is` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_MATCHING_LETTER_IN THEN
    EXISTS_TAC `tt:idx->num` THEN ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`;
                 `\x y. ring_mul k ((v:idx->idx->A) L x) (v L y)`;
                 `a:idx->idx->A`] RH_REFLECTION_MIRROR_TWIST_MATCHING_FLIP) THEN
  ASM_SIMP_TAC[RING_MUL; RH_REFLECTION_MIRROR_TWIST_MATCHING_CONTRACT]);;
