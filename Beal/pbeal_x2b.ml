(* ========================================================================= *)
(* Two short independent vectors in a lattice of rank two given by local     *)
(* boxes at finitely many primes (PBEAL_X2_BOXES, the statement that HEIGHT  *)
(* Section 8 needs), the same for lattices given by local frames             *)
(* (PBEAL_X2B_FRAMES_IN, the common core), and one nonzero vector in boxes   *)
(* at all finite places (PBEAL_X2_BOX_MINKOWSKI).                            *)
(*                                                                           *)
(* Source: HEIGHT, Section 8.2 (in the proof of the lemma on short rows at   *)
(* bounded gaps).                                                            *)
(*                                                                           *)
(* PBEAL_X2B_FRAMES_IN: C depends on k only; for a finite set S of finite    *)
(* places and frames c1 P, c2 P in k^2 (P in S) with nonzero determinants    *)
(* there are x, y in k^2 with det(x,y) <> 0, integral outside S, in O_P c1 P *)
(* + O_P c2 P at every P in S, with sup norms M1, M2 and log M1 + log M2 <=  *)
(* C - sum_P weight_P log|det(c1 P,c2 P)|_P. Proof: a positive integer N     *)
(* with N c_i P integral (PBEAL_X2B_COMMON_DENOM); the frames N c_i P on S   *)
(* and N e_1, N e_2 at the other primes dividing N; PBEAL_X2B_INDEX and      *)
(* PBEAL_X2_RANK2 (PBEAL_X2B_FRAMES_A); division by N; the product formula   *)
(* for N (PBEAL_X2B_NUM_PRODUCT). C = log(C0)/[k:Q], with C0 the constant of *)
(* PBEAL_X2B_FRAMES_A.                                                       *)
(*                                                                           *)
(* PBEAL_X2_BOXES: frames b1 P, b2 P with unit determinant at P and radii    *)
(* exp(w1 P), exp(w2 P), which are values of the absolute value outside a    *)
(* fixed finite set A0; C depends on k and A0. Proof: PBEAL_X2B_FRAMES_IN    *)
(* for c_i P = a_i P b_i P with |a_i P|_P the largest value at most          *)
(* exp(w_i P) (PBEAL_X2B_ROUND; at the places of A0 this loses at most the   *)
(* factor p^(1/e_P), which is the sum over A0 in the constant); the          *)
(* coefficients of x in the frame by Cramer's rule (PBEAL_X2B_BOX_OF_IN).    *)
(*                                                                           *)
(* PBEAL_X2_BOX_MINKOWSKI: boxes at all finite places, standard              *)
(* ((1,0),(0,1), radii 1) outside a finite set; r with mean m (in the sense  *)
(* of tr_arith_gauge_has_mean), r <= w1 + w2 at the finite places, r <= 0 at *)
(* the infinite places; one nonzero vector in all boxes with all conjugates  *)
(* at most exp(C - m/2). Proof: PBEAL_X2_BOXES for the set of the            *)
(* non-standard places; m <= sum weight (w1 + w2); the shorter of the two    *)
(* vectors; C is half the constant of PBEAL_X2_BOXES.                        *)
(*                                                                           *)
(* The statements cover: S empty; places of S inside A0 (arbitrary real      *)
(* radii); radii outside the value group; independence over k (not only      *)
(* nonzero); C independent of S, of the frames and of the radii; frames that *)
(* are not integral at P.                                                    *)
(*                                                                           *)
(* Inputs: Beal/pbeal_x2r.ml (PBEAL_X2_RANK2), Beal/pbeal_x2b_a.ml           *)
(* (PBEAL_X2B_INDEX), the place files Tensor/tr_arith_place_value.ml,        *)
(* Tensor/tr_arith_place_product.ml, Tensor/tr_arith_gauge_basic.ml. Used in *)
(* Beal/beal_neutral_substitution_minkowski.ml (PBEAL_X2_BOX_MINKOWSKI).     *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_x2r.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A common integer denominator; scaling of frames; the product formula      *)
(* for a positive integer.                                                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_COMMON_DENOM = prove
 (`!(k:A ring) X.
        number_field k /\ FINITE X /\ X SUBSET ring_carrier k
        ==> ?N. ~(N = 0) /\
                !x. x IN X
                    ==> ring_mul k (ring_of_num k N) x IN
                        ring_carrier(ring_of_integers k)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT; INSERT_SUBSET] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `1` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?m. ~(m = 0) /\
        ring_mul k (ring_of_num k m) (x:A) IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
     (SPEC `d:int` INT_IMAGE) THEN
    EXISTS_TAC `m:num` THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [INT_OF_NUM_EQ; INT_NEG_EQ_0; RING_OF_INT_OF_NUM; RING_OF_INT_NEG]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k m) (x:A) =
      ring_neg k (ring_mul k (ring_neg k (ring_of_num k m)) x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `(a:A) IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r a b = ring_neg r (ring_mul r (ring_neg r a) b)`) THEN
      ASM_REWRITE_TAC[RING_OF_NUM];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `N * m:num` THEN ASM_SMT_TAC[MULT_EQ_0; RING_OF_NUM_MUL; RING_MUL_ASSOC]);;

let PBEAL_X2B_SCALE_ID = prove
 (`!(f:A ring) a z1 z2 c11 c12 c21 c22.
        field f /\ a IN ring_carrier f /\ z1 IN ring_carrier f /\
        z2 IN ring_carrier f /\ c11 IN ring_carrier f /\
        c12 IN ring_carrier f /\ c21 IN ring_carrier f /\
        c22 IN ring_carrier f /\ ~(a = ring_0 f)
        ==> ring_sub f (ring_mul f z1 (ring_mul f a c22))
                       (ring_mul f z2 (ring_mul f a c21)) =
            ring_mul f (ring_mul f a a)
              (ring_sub f (ring_mul f (ring_div f z1 a) c22)
                          (ring_mul f (ring_div f z2 a) c21)) /\
            ring_sub f (ring_mul f (ring_mul f a c11) z2)
                       (ring_mul f (ring_mul f a c12) z1) =
            ring_mul f (ring_mul f a a)
              (ring_sub f (ring_mul f c11 (ring_div f z2 a))
                          (ring_mul f c12 (ring_div f z1 a))) /\
            ring_sub f (ring_mul f (ring_mul f a c11) (ring_mul f a c22))
                       (ring_mul f (ring_mul f a c12) (ring_mul f a c21)) =
            ring_mul f (ring_mul f a a)
              (ring_sub f (ring_mul f c11 c22) (ring_mul f c12 c21))`,
  FIELD_TAC);;

let PBEAL_X2B_IN_SCALE = prove
 (`!(k:A ring) P (c1:A#A) (c2:A#A) (z:A#A) a.
        number_field k /\ P IN tr_arith_fin_place k /\
        FST c1 IN ring_carrier k /\ SND c1 IN ring_carrier k /\
        FST c2 IN ring_carrier k /\ SND c2 IN ring_carrier k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        pbeal_x2_in k P (ring_mul k a (FST c1),ring_mul k a (SND c1))
                        (ring_mul k a (FST c2),ring_mul k a (SND c2)) z
        ==> pbeal_x2_in k P c1 c2 (ring_div k (FST z) a,ring_div k (SND z) a)`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_in; pbeal_x2_det] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `P:A->bool`; `c11:A`; `c12:A`; `c21:A`; `c22:A`;
    `z1:A`; `z2:A`; `a:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_div k (z1:A) a IN ring_carrier k /\
    ring_div k (z2:A) a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL; RING_INV]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_binary "real_le" (concl th) &&
    can (find_term (fun t -> t = `c22:A` || t = `c11:A`)) (concl th)))) THEN
  ASM_SIMP_TAC[PBEAL_X2B_SCALE_ID; REAL_LT_MUL; RING_MUL; RING_SUB; REAL_LE_LMUL_EQ;
    PBEAL_X2B_ABV]);;

let PBEAL_X2B_NUM_PRODUCT = prove
 (`!(k:A ring) s N.
        number_field k /\ ~(N = 0) /\ FINITE s /\
        s SUBSET tr_arith_fin_place k /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN s)
             ==> tr_arith_fin_place_abv k P (ring_of_num k N) = &1)
        ==> product s
              (\P. inv(tr_arith_fin_place_abv k P (ring_of_num k N) pow
                       tr_arith_fin_place_deg k P)) =
            &N pow (extension_degree(subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k N:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_EQ_0; number_field; DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k N:A`]
    TR_ARITH_GAUGE_EMBEDDINGS_NORM_PRODUCT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `product (complex_embeddings (k:A ring)) (\g. norm(g(ring_of_num k N:A))) =
    &N pow n`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PRODUCT_EQ; PBEAL_X2R_EMB; COMPLEX_NORM_CX; PRODUCT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (tr_arith_fin_place k)
      (\P. tr_arith_fin_place_abv k P (ring_of_num k N:A) pow
           tr_arith_fin_place_deg k P) =
    product s
      (\P. tr_arith_fin_place_abv k P (ring_of_num k N) pow
           tr_arith_fin_place_deg k P)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PRODUCT_SUPERSET THEN ASM_SIMP_TAC[REAL_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_INV] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Integral frames: the index bound and PBEAL_X2_RANK2.                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_FRAMES_A = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. &0 < C /\
                !s (d1:(A->bool)->A#A) (d2:(A->bool)->A#A).
                   FINITE s /\ s SUBSET tr_arith_fin_place k /\
                   (!P. P IN s
                        ==> FST(d1 P) IN ring_carrier(ring_of_integers k) /\
                            SND(d1 P) IN ring_carrier(ring_of_integers k) /\
                            FST(d2 P) IN ring_carrier(ring_of_integers k) /\
                            SND(d2 P) IN ring_carrier(ring_of_integers k) /\
                            ~(pbeal_x2_det k (d1 P) (d2 P) = ring_0 k))
                   ==> ?x y M1 M2.
                         FST x IN ring_carrier(ring_of_integers k) /\
                         SND x IN ring_carrier(ring_of_integers k) /\
                         FST y IN ring_carrier(ring_of_integers k) /\
                         SND y IN ring_carrier(ring_of_integers k) /\
                         ~(pbeal_x2_det k x y = ring_0 k) /\
                         (!P. P IN s
                              ==> pbeal_x2_in k P (d1 P) (d2 P) x /\
                                  pbeal_x2_in k P (d1 P) (d2 P) y) /\
                         &0 < M1 /\ &0 < M2 /\
                         (!g. g IN complex_embeddings k
                              ==> norm(g(FST x)) <= M1 /\
                                  norm(g(SND x)) <= M1 /\
                                  norm(g(FST y)) <= M2 /\
                                  norm(g(SND y)) <= M2) /\
                         (M1 * M2) pow
                         (extension_degree(subfield_generated k {},k) I) <=
                         C * product s
                              (\P. inv(tr_arith_fin_place_abv k P
                                         (pbeal_x2_det k (d1 P) (d2 P)) pow
                                       tr_arith_fin_place_deg k P))`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rank2")) o
    MATCH_MP PBEAL_X2_RANK2) THEN
  EXISTS_TAC `C0:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  SUBGOAL_THEN `!P:A->bool. P IN s ==> P IN tr_arith_fin_place k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_X2B_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:A#A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `L = {z:A#A | FST z IN ring_carrier(ring_of_integers k) /\
                 SND z IN ring_carrier(ring_of_integers k) /\
                 !P. P IN s ==> pbeal_x2_in k P (d1 P) (d2 P) z}` THEN
  REMOVE_THEN "rank2" (MP_TAC o SPECL [`L:A#A->bool`; `R:A#A->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[PBEAL_X2B_IN_ADD];
      ASM_SIMP_TAC[PBEAL_X2B_IN_MUL; TR_ARITH_FIN_PLACE_ABV_LE_ONE];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A#A` (X_CHOOSE_THEN `y:A#A`
   (X_CHOOSE_THEN `M1:real` (X_CHOOSE_THEN `M2:real` STRIP_ASSUME_TAC)))) THEN
  UNDISCH_TAC `(x:A#A) IN L` THEN UNDISCH_TAC `(y:A#A) IN L` THEN
  EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM pbeal_x2_det]) THEN
  MAP_EVERY EXISTS_TAC [`x:A#A`; `y:A#A`; `M1:real`; `M2:real`] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `C0 * &(CARD(R:A#A->bool))` THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Frames in k^2: clearing denominators.                                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_MUL_DIV = prove
 (`!(f:A ring) a x.
        field f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        ~(a = ring_0 f)
        ==> ring_mul f a (ring_div f x a) = x`,
  FIELD_TAC);;

let PBEAL_X2B_DET_SCALED = prove
 (`!(k:A ring) (c1:A#A) (c2:A#A) a.
        FST c1 IN ring_carrier k /\ SND c1 IN ring_carrier k /\
        FST c2 IN ring_carrier k /\ SND c2 IN ring_carrier k /\
        a IN ring_carrier k
        ==> pbeal_x2_det k (ring_mul k a (FST c1),ring_mul k a (SND c1))
                           (ring_mul k a (FST c2),ring_mul k a (SND c2)) =
            ring_mul k (ring_mul k a a) (pbeal_x2_det k c1 c2)`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_det] THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let PBEAL_X2B_IN_STD = prove
 (`!(k:A ring) P (z:A#A).
        number_field k /\ P IN tr_arith_fin_place k /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> (pbeal_x2_in k P (ring_1 k,ring_0 k) (ring_0 k,ring_1 k) z <=>
             tr_arith_fin_place_abv k P (FST z) <= &1 /\
             tr_arith_fin_place_abv k P (SND z) <= &1)`,
  ASM_SMT_TAC[pbeal_x2_in; pbeal_x2_det; PBEAL_X2B_ABV; RING_MUL_RID;
    RING_MUL_RZERO; RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_0; RING_1]);;

let PBEAL_X2B_LOG_BOUND = prove
 (`!n m1 m2 C PS.
        ~(n = 0) /\ &0 < m1 /\ &0 < m2 /\ &0 < C /\ &0 < PS /\
        (m1 * m2) pow n <= C * PS
        ==> &n * (log m1 + log m2) <= log C + log PS`,
  ASM_SMT_TAC[REAL_LT_MUL; LOG_MONO_LE_IMP; REAL_POW_LT; LOG_POW; LOG_MUL]);;

let PBEAL_X2B_FRAMES_IN = prove
 (`!(k:A ring).
        number_field k
        ==> ?C. !s (c1:(A->bool)->A#A) (c2:(A->bool)->A#A).
                  FINITE s /\ s SUBSET tr_arith_fin_place k /\
                  (!P. P IN s
                       ==> FST(c1 P) IN ring_carrier k /\
                           SND(c1 P) IN ring_carrier k /\
                           FST(c2 P) IN ring_carrier k /\
                           SND(c2 P) IN ring_carrier k /\
                           ~(pbeal_x2_det k (c1 P) (c2 P) = ring_0 k))
                  ==> ?x y M1 M2.
                        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
                        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
                        ~(pbeal_x2_det k x y = ring_0 k) /\
                        (!P. P IN tr_arith_fin_place k /\ ~(P IN s)
                             ==> tr_arith_fin_place_abv k P (FST x) <= &1 /\
                                 tr_arith_fin_place_abv k P (SND x) <= &1 /\
                                 tr_arith_fin_place_abv k P (FST y) <= &1 /\
                                 tr_arith_fin_place_abv k P (SND y) <= &1) /\
                        (!P. P IN s
                             ==> pbeal_x2_in k P (c1 P) (c2 P) x /\
                                 pbeal_x2_in k P (c1 P) (c2 P) y) /\
                        &0 < M1 /\ &0 < M2 /\
                        (!g. g IN complex_embeddings k
                             ==> norm(g(FST x)) <= M1 /\ norm(g(SND x)) <= M1 /\
                                 norm(g(FST y)) <= M2 /\ norm(g(SND y)) <= M2) /\
                        log M1 + log M2 <=
                        C - sum s (\P. tr_arith_place_weight k (INR P) *
                                       log(tr_arith_fin_place_abv k P
                                             (pbeal_x2_det k (c1 P) (c2 P))))`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fa")) o
    MATCH_MP PBEAL_X2B_FRAMES_A) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  EXISTS_TAC `log C0 / &n` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!P:A->bool. P IN s ==> P IN tr_arith_fin_place k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  (* the integer N, and a for N in k *)
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (\P. FST((c1:(A->bool)->A#A) P)) s UNION
     IMAGE (\P. SND((c1:(A->bool)->A#A) P)) s UNION
     IMAGE (\P. FST((c2:(A->bool)->A#A) P)) s UNION
     IMAGE (\P. SND((c2:(A->bool)->A#A) P)) s`]
   PBEAL_X2B_COMMON_DENOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; UNION_SUBSET; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; FORALL_AND_THM; FORALL_IN_IMAGE;
              TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_of_num k N IN ring_carrier k /\ ~(ring_of_num (k:A ring) N = ring_0 k) /\
    ring_of_num k N IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_EQ_0; number_field; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  (* the enlarged set of places and the frames on it *)
  ABBREV_TAC
   `s' = s UNION
         {P | P IN tr_arith_fin_place k /\
              ~(tr_arith_fin_place_abv k P (ring_of_num (k:A ring) N) = &1)}` THEN
  SUBGOAL_THEN
   `FINITE(s':(A->bool)->bool) /\ s' SUBSET tr_arith_fin_place k /\
    s SUBSET s' /\
    (!P. P IN tr_arith_fin_place k /\ ~(P IN s')
         ==> tr_arith_fin_place_abv k P (ring_of_num (k:A ring) N) = &1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s'" THEN
    ASM_SIMP_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM; UNION_SUBSET; SUBSET_UNION;
      TR_ARITH_FIN_PLACE_EVENTUALLY_ONE] THEN
    (CONJ_TAC THENL [SET_TAC[]; MESON_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:A->bool. P IN s' ==> P IN tr_arith_fin_place k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product s'
      (\P. inv(tr_arith_fin_place_abv k P (ring_of_num (k:A ring) N) pow
               tr_arith_fin_place_deg k P)) = &N pow n`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PBEAL_X2B_NUM_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC `a:A = ring_of_num k N` THEN
  SUBGOAL_THEN
   `?c1' c2'.
        (!P. P IN s ==> c1' P = (c1:(A->bool)->A#A) P /\
                        c2' P = (c2:(A->bool)->A#A) P) /\
        (!P. ~(P IN s) ==> c1' P = (ring_1 k:A,ring_0 k:A) /\
                           c2' P = (ring_0 k:A,ring_1 k:A))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\P:A->bool. if P IN s then (c1:(A->bool)->A#A) P
                            else (ring_1 k,ring_0 k)` THEN
    EXISTS_TAC `\P:A->bool. if P IN s then (c2:(A->bool)->A#A) P
                            else (ring_0 k,ring_1 k)` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:A->bool.
        FST((c1':(A->bool)->A#A) P) IN ring_carrier k /\
        SND(c1' P) IN ring_carrier k /\
        FST((c2':(A->bool)->A#A) P) IN ring_carrier k /\
        SND(c2' P) IN ring_carrier k /\
        ~(pbeal_x2_det k (c1' P) (c2' P) = ring_0 k) /\
        pbeal_x2_det k (c1' P) (c2' P) IN ring_carrier k /\
        (P IN s'
         ==> ring_mul k a (FST(c1' P)) IN ring_carrier(ring_of_integers k) /\
             ring_mul k a (SND(c1' P)) IN ring_carrier(ring_of_integers k) /\
             ring_mul k a (FST(c2' P)) IN ring_carrier(ring_of_integers k) /\
             ring_mul k a (SND(c2' P)) IN ring_carrier(ring_of_integers k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `(P:A->bool) IN s` THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[pbeal_x2_det] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL];
      ASM_SIMP_TAC[pbeal_x2_det; RING_MUL_RID; RING_MUL_LZERO;
                   RING_SUB_RZERO; FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  REMOVE_THEN "fa" (MP_TAC o SPECL
   [`s':(A->bool)->bool`;
    `\P:A->bool. (ring_mul k a (FST((c1':(A->bool)->A#A) P)),
                  ring_mul k a (SND(c1' P)))`;
    `\P:A->bool. (ring_mul k a (FST((c2':(A->bool)->A#A) P)),
                  ring_mul k a (SND(c2' P)))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[PBEAL_X2B_DET_SCALED; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A#A` (X_CHOOSE_THEN `y:A#A`
   (X_CHOOSE_THEN `M1:real` (X_CHOOSE_THEN `M2:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `FST(x:A#A) IN ring_carrier k /\ SND x IN ring_carrier k /\
    FST(y:A#A) IN ring_carrier k /\ SND y IN ring_carrier k /\
    ring_div k (FST x) a IN ring_carrier k /\
    ring_div k (SND x) a IN ring_carrier k /\
    ring_div k (FST y) a IN ring_carrier k /\
    ring_div k (SND y) a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s'
        ==> pbeal_x2_in k P ((c1':(A->bool)->A#A) P) (c2' P)
              (ring_div k (FST(x:A#A)) a,ring_div k (SND x) a) /\
            pbeal_x2_in k P (c1' P) (c2' P)
              (ring_div k (FST(y:A#A)) a,ring_div k (SND y) a)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2B_IN_SCALE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_div k (FST(x:A#A)) a,ring_div k (SND x) a):A#A`;
    `(ring_div k (FST(y:A#A)) a,ring_div k (SND y) a):A#A`;
    `M1 / &N`; `M2 / &N`] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN REPEAT CONJ_TAC THENL
   [(* independence *)
    MP_TAC(ISPECL
     [`k:A ring`;
      `(ring_div k (FST(x:A#A)) a,ring_div k (SND x) a):A#A`;
      `(ring_div k (FST(y:A#A)) a,ring_div k (SND y) a):A#A`; `a:A`]
     PBEAL_X2B_DET_SCALED) THEN
    ASM_SMT_TAC[PBEAL_X2B_MUL_DIV; RING_MUL_RZERO];
    (* integrality outside s *)
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN s'` THENL
     [ASM_SMT_TAC[PBEAL_X2B_IN_STD];
      ASM_SMT_TAC[PBEAL_X2B_ABV]];
    (* the local conditions *)
    ASM_SMT_TAC[];
    (* the archimedean bounds *)
    ASM_SMT_TAC[PBEAL_X2R_EMB; COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> &0 < tr_arith_fin_place_abv k P
                   (pbeal_x2_det k ((c1:(A->bool)->A#A) P) (c2 P))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2B_ABV];
    ALL_TAC] THEN
  ABBREV_TAC
   `PS = product s
          (\P. inv(tr_arith_fin_place_abv k P
                     (pbeal_x2_det k ((c1:(A->bool)->A#A) P) (c2 P)) pow
                   tr_arith_fin_place_deg k P))` THEN
  SUBGOAL_THEN
   `product s'
      (\P. inv(tr_arith_fin_place_abv k P
                (pbeal_x2_det k
                  (ring_mul k a (FST((c1':(A->bool)->A#A) P)),
                   ring_mul k a (SND(c1' P)))
                  (ring_mul k a (FST((c2':(A->bool)->A#A) P)),
                   ring_mul k a (SND(c2' P)))) pow
               tr_arith_fin_place_deg k P)) =
    (&N pow n * &N pow n) * PS`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `product s'
       (\P. (inv(tr_arith_fin_place_abv k P (a:A) pow
                 tr_arith_fin_place_deg k P) *
             inv(tr_arith_fin_place_abv k P a pow
                 tr_arith_fin_place_deg k P)) *
            inv(tr_arith_fin_place_abv k P
                  (pbeal_x2_det k ((c1':(A->bool)->A#A) P) (c2' P)) pow
                tr_arith_fin_place_deg k P))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PBEAL_X2B_ABV; PBEAL_X2B_DET_SCALED; REAL_POW_MUL;
        REAL_INV_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_MUL] THEN AP_TERM_TAC THEN
    EXPAND_TAC "PS" THEN
    TRANS_TAC EQ_TRANS
     `product s
       (\P. inv(tr_arith_fin_place_abv k P
                  (pbeal_x2_det k ((c1':(A->bool)->A#A) P) (c2' P)) pow
                tr_arith_fin_place_deg k P))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_SUPERSET THEN
      ASM_SMT_TAC[PBEAL_X2B_ABV; pbeal_x2_det; RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO;
        REAL_POW_ONE; REAL_INV_1];
      MATCH_MP_TAC PRODUCT_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `log PS =
     --sum s (\P. &(tr_arith_fin_place_deg k P) *
                  log(tr_arith_fin_place_abv k P
                       (pbeal_x2_det k ((c1:(A->bool)->A#A) P) (c2 P))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_PRODUCT; REAL_LT_INV_EQ; REAL_POW_LT; SUM_NEG; SUM_EQ; LOG_INV; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M1 / &N * M2 / &N) pow n <= C0 * PS` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(M1 / &N * M2 / &N) pow n = (M1 * M2) pow n / (&N pow n * &N pow n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL; GSYM REAL_POW_DIV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `&0 < &N` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `M1 / &N`; `M2 / &N`; `C0:real`; `PS:real`]
    PBEAL_X2B_LOG_BOUND) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; tr_arith_place_weight;
    tr_arith_place_deg; REAL_ARITH `a / b * c = (a * c) * inv b`; SUM_RMUL] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; PRODUCT_POS_LT; REAL_LT_INV_EQ; REAL_POW_LT]);;

(* ------------------------------------------------------------------------- *)
(* Radii: rounding down to the value group; coefficients in a frame.         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_ZPOW_EXP = prove
 (`!x m. &0 < x ==> x zpow m = exp(real_of_int m * log x)`,
  ASM_SMT_TAC[INT_IMAGE; REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_EXP_NEG; REAL_EXP_N; EXP_LOG]);;

let PBEAL_X2B_INT_LT_LE = prove
 (`!j m. real_of_int j < real_of_int m + &1 ==> real_of_int j <= real_of_int m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_add_th; GSYM int_lt; GSYM int_le] THEN
  INT_ARITH_TAC);;

let PBEAL_X2B_ROUND = prove
 (`!(k:A ring) P w.
        number_field k /\ P IN tr_arith_fin_place k
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                tr_arith_fin_place_abv k P a <= exp w /\
                w <= log(tr_arith_fin_place_abv k P a) +
                     log(tr_arith_fin_place_step k P) /\
                !c. c IN ring_carrier k /\
                    tr_arith_fin_place_abv k P c <= exp w
                    ==> tr_arith_fin_place_abv k P c <=
                        tr_arith_fin_place_abv k P a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ONE_LT_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < tr_arith_fin_place_step (k:A ring) P` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(tr_arith_fin_place_step (k:A ring) P)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `L = log(tr_arith_fin_place_step (k:A ring) P)` THEN
  MP_TAC(SPEC_ALL PBEAL_X2B_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `w / L` FLOOR) THEN
  ABBREV_TAC `m = int_of_real(floor(w / L))` THEN
  SUBGOAL_THEN `floor(w / L) = real_of_int m` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:int`]
    TR_ARITH_FIN_PLACE_EXISTS_ABV_EQ_STEP_ZPOW) THEN
  ASM_SIMP_TAC[PBEAL_X2B_ZPOW_EXP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE; LOG_EXP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `c:A = ring_0 k` THENL
     [ASM_REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A`]
      TR_ARITH_FIN_PLACE_ABV_EQ_STEP) THEN
    ASM_SIMP_TAC[PBEAL_X2B_ZPOW_EXP] THEN
    ABBREV_TAC `j = --(dedekind_valuation (ring_of_integers k,k) I P (c:A))` THEN
    DISCH_TAC THEN
    UNDISCH_TAC `tr_arith_fin_place_abv k P (c:A) <= exp w` THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC PBEAL_X2B_INT_LT_LE THEN
    SUBGOAL_THEN `real_of_int j * L < (real_of_int m + &1) * L` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]]);;

let PBEAL_X2B_REAL2 = prove
 (`!u v p q d. &0 < u /\ &0 < v /\ d = &1 /\
               v * p <= (u * v) * d /\ u * q <= (u * v) * d
               ==> p <= u /\ q <= v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_LCANCEL_IMP THENL
   [EXISTS_TAC `v:real`; EXISTS_TAC `u:real`] THEN
  ASM_SMT_TAC[]);;

let PBEAL_X2B_REAL3 = prove
 (`!W x1 x2 l1 l2 e.
        &0 <= W /\ x1 <= l1 + e /\ x2 <= l2 + e
        ==> W * (x1 + x2) <= W * (l1 + l2) + &2 * W * e`,
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let PBEAL_X2B_BOX_OF_IN = prove
 (`!(k:A ring) P (b1:A#A) (b2:A#A) a1 a2 (x:A#A).
        number_field k /\ P IN tr_arith_fin_place k /\
        FST b1 IN ring_carrier k /\ SND b1 IN ring_carrier k /\
        FST b2 IN ring_carrier k /\ SND b2 IN ring_carrier k /\
        tr_arith_fin_place_abv k P (pbeal_x2_det k b1 b2) = &1 /\
        a1 IN ring_carrier k /\ ~(a1 = ring_0 k) /\
        a2 IN ring_carrier k /\ ~(a2 = ring_0 k) /\
        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
        pbeal_x2_in k P (ring_mul k a1 (FST b1),ring_mul k a1 (SND b1))
                        (ring_mul k a2 (FST b2),ring_mul k a2 (SND b2)) x
        ==> ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                    tr_arith_fin_place_abv k P c1 <=
                    tr_arith_fin_place_abv k P a1 /\
                    tr_arith_fin_place_abv k P c2 <=
                    tr_arith_fin_place_abv k P a2 /\
                    FST x = ring_add k (ring_mul k c1 (FST b1))
                                       (ring_mul k c2 (FST b2)) /\
                    SND x = ring_add k (ring_mul k c1 (SND b1))
                                       (ring_mul k c2 (SND b2))`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_in; pbeal_x2_det] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `P:A->bool`; `b11:A`; `b12:A`; `b21:A`; `b22:A`;
    `a1:A`; `a2:A`; `x1:A`; `x2:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `x1:A`; `x2:A`; `b11:A`; `b12:A`; `b21:A`;
    `b22:A`] PBEAL_X2B_BOX_ID) THEN
  ASM_SMT_TAC[RING_MUL; PBEAL_X2B_REAL2; REAL_DIV_1; ring_div; RING_SUB; RING_INV; PBEAL_X2B_ABV]);;

(* ------------------------------------------------------------------------- *)
(* PBEAL_X2_BOXES (HEIGHT, Section 8.2).                                     *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2B_DET_SCALED2 = prove
 (`!(k:A ring) (b1:A#A) (b2:A#A) a1 a2.
        FST b1 IN ring_carrier k /\ SND b1 IN ring_carrier k /\
        FST b2 IN ring_carrier k /\ SND b2 IN ring_carrier k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k
        ==> pbeal_x2_det k (ring_mul k a1 (FST b1),ring_mul k a1 (SND b1))
                           (ring_mul k a2 (FST b2),ring_mul k a2 (SND b2)) =
            ring_mul k (ring_mul k a1 a2) (pbeal_x2_det k b1 b2)`,
  REWRITE_TAC[FORALL_PAIR_THM; pbeal_x2_det] THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let PBEAL_X2_BOXES = prove
 (`!(k:A ring) (A0:(A->bool)->bool).
        number_field k /\ FINITE A0 /\ A0 SUBSET tr_arith_fin_place k
        ==> ?C. !(S:(A->bool)->bool) (b1:(A->bool)->A#A) (b2:(A->bool)->A#A)
                 (w1:(A->bool)->real) (w2:(A->bool)->real).
                  FINITE S /\ S SUBSET tr_arith_fin_place k /\
                  (!P. P IN S
                       ==> FST(b1 P) IN ring_carrier k /\ SND(b1 P) IN ring_carrier k /\
                           FST(b2 P) IN ring_carrier k /\ SND(b2 P) IN ring_carrier k /\
                           tr_arith_fin_place_abv k P
                             (ring_sub k (ring_mul k (FST(b1 P)) (SND(b2 P)))
                                         (ring_mul k (SND(b1 P)) (FST(b2 P)))) = &1) /\
                  (!P. P IN S /\ ~(P IN A0)
                       ==> (?a. a IN ring_carrier k /\
                                tr_arith_fin_place_abv k P a = exp(w1 P)) /\
                           (?a. a IN ring_carrier k /\
                                tr_arith_fin_place_abv k P a = exp(w2 P)))
                  ==> ?x y M1 M2.
                        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
                        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
                        ~(ring_sub k (ring_mul k (FST x) (SND y))
                                     (ring_mul k (SND x) (FST y)) = ring_0 k) /\
                        (!P. P IN tr_arith_fin_place k /\ ~(P IN S)
                             ==> tr_arith_fin_place_abv k P (FST x) <= &1 /\
                                 tr_arith_fin_place_abv k P (SND x) <= &1 /\
                                 tr_arith_fin_place_abv k P (FST y) <= &1 /\
                                 tr_arith_fin_place_abv k P (SND y) <= &1) /\
                        (!P. P IN S
                             ==> (?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                                          tr_arith_fin_place_abv k P c1 <= exp(w1 P) /\
                                          tr_arith_fin_place_abv k P c2 <= exp(w2 P) /\
                                          FST x = ring_add k (ring_mul k c1 (FST(b1 P)))
                                                             (ring_mul k c2 (FST(b2 P))) /\
                                          SND x = ring_add k (ring_mul k c1 (SND(b1 P)))
                                                             (ring_mul k c2 (SND(b2 P)))) /\
                                 (?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                                          tr_arith_fin_place_abv k P c1 <= exp(w1 P) /\
                                          tr_arith_fin_place_abv k P c2 <= exp(w2 P) /\
                                          FST y = ring_add k (ring_mul k c1 (FST(b1 P)))
                                                             (ring_mul k c2 (FST(b2 P))) /\
                                          SND y = ring_add k (ring_mul k c1 (SND(b1 P)))
                                                             (ring_mul k c2 (SND(b2 P))))) /\
                        &0 < M1 /\ &0 < M2 /\
                        (!g. g IN complex_embeddings k
                             ==> norm(g(FST x)) <= M1 /\ norm(g(SND x)) <= M1 /\
                                 norm(g(FST y)) <= M2 /\ norm(g(SND y)) <= M2) /\
                        log M1 + log M2 <=
                        C - sum S (\P. tr_arith_place_weight k (INR P) * (w1 P + w2 P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (LABEL_TAC "fin") o
    MATCH_MP PBEAL_X2B_FRAMES_IN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  EXISTS_TAC
   `C1 + sum A0 (\P. &2 * tr_arith_place_weight (k:A ring) (INR P) *
                     log(tr_arith_fin_place_step k P))` THEN
  MAP_EVERY X_GEN_TAC
   [`s:(A->bool)->bool`; `b1:(A->bool)->A#A`; `b2:(A->bool)->A#A`;
    `w1:(A->bool)->real`; `w2:(A->bool)->real`] THEN
  REWRITE_TAC[GSYM pbeal_x2_det] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN tr_arith_fin_place k
        ==> &0 < tr_arith_place_weight (k:A ring) (INR P) /\
            &0 < log(tr_arith_fin_place_step k P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS; TR_ARITH_FIN_PLACE_PLACE_EQ; LOG_POS_LT;
     TR_ARITH_FIN_PLACE_ONE_LT_STEP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. (!P. P IN s /\ ~(P IN A0)
             ==> ?a. a IN ring_carrier k /\
                     tr_arith_fin_place_abv k P a = exp(w P))
        ==> ?a. !P. P IN s
                    ==> (a:(A->bool)->A) P IN ring_carrier k /\
                        ~(a P = ring_0 k) /\
                        tr_arith_fin_place_abv k P (a P) <= exp(w P) /\
                        w P <= log(tr_arith_fin_place_abv k P (a P)) +
                               (if P IN A0
                                then log(tr_arith_fin_place_step k P)
                                else &0) /\
                        !c. c IN ring_carrier k /\
                            tr_arith_fin_place_abv k P c <= exp(w P)
                            ==> tr_arith_fin_place_abv k P c <=
                                tr_arith_fin_place_abv k P (a P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(A->bool)->real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[PBEAL_X2B_ROUND; LOG_EXP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `w1:(A->bool)->real`) THEN
  (ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a1:(A->bool)->A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w2:(A->bool)->real`) THEN
  (ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a2:(A->bool)->A`) THEN
  SUBGOAL_THEN
   `!P. P IN s
        ==> pbeal_x2_det k ((b1:(A->bool)->A#A) P) (b2 P) IN ring_carrier k /\
            ~(pbeal_x2_det k (ring_mul k ((a1:(A->bool)->A) P) (FST((b1:(A->bool)->A#A)
                P)),ring_mul k (a1 P) (SND(b1 P))) (ring_mul k ((a2:(A->bool)->A) P)
                (FST((b2:(A->bool)->A#A) P)),ring_mul k (a2 P) (SND(b2 P))) = ring_0 k) /\
            log(tr_arith_fin_place_abv k P (pbeal_x2_det k (ring_mul k ((a1:(A->bool)->A) P)
                (FST((b1:(A->bool)->A#A) P)),ring_mul k (a1 P) (SND(b1 P))) (ring_mul k
                ((a2:(A->bool)->A) P) (FST((b2:(A->bool)->A#A) P)),ring_mul k (a2 P) (SND(b2
                P))))) =
            log(tr_arith_fin_place_abv k P ((a1:(A->bool)->A) P)) +
            log(tr_arith_fin_place_abv k P ((a2:(A->bool)->A) P))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2B_ABV; pbeal_x2_det; RING_SUB; RING_MUL; PBEAL_X2B_DET_SCALED2;
     FIELD_MUL_EQ_0; LOG_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "fin" (MP_TAC o SPECL
   [`s:(A->bool)->bool`;
    `\P:A->bool. (ring_mul k ((a1:(A->bool)->A) P) (FST((b1:(A->bool)->A#A) P)),
                  ring_mul k (a1 P) (SND(b1 P)))`;
    `\P:A->bool. (ring_mul k ((a2:(A->bool)->A) P) (FST((b2:(A->bool)->A#A) P)),
                  ring_mul k (a2 P) (SND(b2 P)))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A#A` (X_CHOOSE_THEN `y:A#A`
   (X_CHOOSE_THEN `M1:real` (X_CHOOSE_THEN `M2:real` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`x:A#A`; `y:A#A`; `M1:real`; `M2:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2B_BOX_OF_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\P. tr_arith_place_weight (k:A ring) (INR P) *
               ((w1:(A->bool)->real) P + w2 P)) <=
    sum s (\P. tr_arith_place_weight k (INR P) *
               log(tr_arith_fin_place_abv k P (pbeal_x2_det k (ring_mul k ((a1:(A->bool)->A) P)
                   (FST((b1:(A->bool)->A#A) P)),ring_mul k (a1 P) (SND(b1 P))) (ring_mul k
                   ((a2:(A->bool)->A) P) (FST((b2:(A->bool)->A#A) P)),ring_mul k (a2 P) (SND(b2
                   P)))))) +
    sum s (\P. &2 * tr_arith_place_weight k (INR P) *
               (if P IN A0 then log(tr_arith_fin_place_step k P) else &0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_ADD; SUM_LE; PBEAL_X2B_REAL3];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\P. &2 * tr_arith_place_weight (k:A ring) (INR P) *
               (if P IN A0 then log(tr_arith_fin_place_step k P) else &0)) <=
    sum A0 (\P. &2 * tr_arith_place_weight k (INR P) *
                log(tr_arith_fin_place_step k P))`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum {P | P IN s /\ P IN A0} (\P. &2 * tr_arith_place_weight (k:A ring)
      (INR P) * log(tr_arith_fin_place_step k P))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
      ASM_SMT_TAC[SUM_EQ];
      ASM_SMT_TAC[SUM_SUBSET_SIMPLE; REAL_LE_MUL]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PBEAL_X2_BOX_MINKOWSKI: one nonzero vector in boxes at all finite places. *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2_BOX_MINKOWSKI = prove
 (`!(k:A ring) (A0:(A->bool)->bool).
        number_field k /\ FINITE A0 /\ A0 SUBSET tr_arith_fin_place k
        ==> ?C. !(b1:(A->bool)->A#A) (b2:(A->bool)->A#A)
                 (w1:(A->bool)->real) (w2:(A->bool)->real)
                 (r:(A->real)+(A->bool)->real) m.
                  FINITE {P | P IN tr_arith_fin_place k /\
                              ~(b1 P = (ring_1 k,ring_0 k) /\
                                b2 P = (ring_0 k,ring_1 k) /\
                                w1 P = &0 /\ w2 P = &0)} /\
                  (!P. P IN tr_arith_fin_place k
                       ==> FST(b1 P) IN ring_carrier k /\ SND(b1 P) IN ring_carrier k /\
                           FST(b2 P) IN ring_carrier k /\ SND(b2 P) IN ring_carrier k /\
                           tr_arith_fin_place_abv k P
                             (ring_sub k (ring_mul k (FST(b1 P)) (SND(b2 P)))
                                         (ring_mul k (SND(b1 P)) (FST(b2 P)))) = &1) /\
                  (!P. P IN tr_arith_fin_place k /\ ~(P IN A0)
                       ==> (?a. a IN ring_carrier k /\
                                tr_arith_fin_place_abv k P a = exp(w1 P)) /\
                           (?a. a IN ring_carrier k /\
                                tr_arith_fin_place_abv k P a = exp(w2 P))) /\
                  tr_arith_gauge_has_mean k r m /\
                  (!P. P IN tr_arith_fin_place k ==> r(INR P) <= w1 P + w2 P) /\
                  (!v. v IN infinite_places k ==> r(INL v) <= &0)
                  ==> ?x. FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
                          ~(x = (ring_0 k,ring_0 k)) /\
                          (!P. P IN tr_arith_fin_place k
                               ==> ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                                           tr_arith_fin_place_abv k P c1 <= exp(w1 P) /\
                                           tr_arith_fin_place_abv k P c2 <= exp(w2 P) /\
                                           FST x = ring_add k (ring_mul k c1 (FST(b1 P)))
                                                              (ring_mul k c2 (FST(b2 P))) /\
                                           SND x = ring_add k (ring_mul k c1 (SND(b1 P)))
                                                              (ring_mul k c2 (SND(b2 P)))) /\
                          (!v. v IN infinite_places k
                               ==> v(FST x) <= exp(C - m / &2) /\
                                   v(SND x) <= exp(C - m / &2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X2_BOXES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "boxes")) THEN
  EXISTS_TAC `C0 / &2` THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_arith_gauge_has_mean] THEN STRIP_TAC THEN
  ABBREV_TAC
   `sx = {P | P IN tr_arith_fin_place k /\
              ~((b1:(A->bool)->A#A) P = (ring_1 k,ring_0 k) /\
                (b2:(A->bool)->A#A) P = (ring_0 k,ring_1 k) /\
                (w1:(A->bool)->real) P = &0 /\ (w2:(A->bool)->real) P = &0)}` THEN
  SUBGOAL_THEN
   `(sx:(A->bool)->bool) SUBSET tr_arith_fin_place k /\
    (!P. P IN tr_arith_fin_place k /\ ~(P IN sx)
         ==> (b1:(A->bool)->A#A) P = (ring_1 k,ring_0 k) /\
             (b2:(A->bool)->A#A) P = (ring_0 k,ring_1 k) /\
             (w1:(A->bool)->real) P = &0 /\ (w2:(A->bool)->real) P = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  (* the mean is at most the sum of the volumes *)
  SUBGOAL_THEN
   `m <= sum sx (\P. tr_arith_place_weight (k:A ring) (INR P) *
                     ((w1:(A->bool)->real) P + w2 P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_arith_gauge_mean (k:A ring) r = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[tr_arith_gauge_mean; TR_ARITH_PLACE_FINSUM_SPLIT;
      TR_ARITH_GAUGE_LIGHT_WEIGHTED] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= &0 /\ b <= c ==> a + b <= c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= --x ==> x <= &0`) THEN
      REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_POS_LE THEN
      ASM_SIMP_TAC[infinite_places] THEN
      REWRITE_TAC[GSYM infinite_places] THEN
      X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_MUL_RNEG] THEN ASM_SMT_TAC[REAL_LE_MUL; TR_ARITH_PLACE_WEIGHT_NONNEG];
      ALL_TAC] THEN
    ABBREV_TAC
     `t0 = sx UNION {P | P IN tr_arith_fin_place k /\
                         ~((r:(A->real)+(A->bool)->real) (INR P) = &0)}` THEN
    SUBGOAL_THEN
     `FINITE(t0:(A->bool)->bool) /\ t0 SUBSET tr_arith_fin_place k /\
      sx SUBSET t0 /\
      (!P. P IN tr_arith_fin_place k /\ ~(P IN t0)
           ==> (r:(A->real)+(A->bool)->real) (INR P) = &0)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t0" THEN
      ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; IN_ELIM_THM; UNION_SUBSET; SUBSET_UNION] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{P | INR P IN {v | v IN tr_arith_place k /\
                             ~((r:(A->real)+(A->bool)->real) v = &0)}}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE_INJ THEN
          REWRITE_TAC[injectivity "sum"] THEN
          ASM_SMT_TAC[tr_arith_gauge_light];
          ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; TR_ARITH_FIN_PLACE_PLACE_EQ]];
        SET_TAC[];
        MESON_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t0 (\P. tr_arith_place_weight (k:A ring) (INR P) *
                  ((w1:(A->bool)->real) P + w2 P))` THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `sum t0 (\P. tr_arith_place_weight (k:A ring) (INR P) *
        (r:(A->real)+(A->bool)->real) (INR P))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_SUPERSET THEN
        ASM_SIMP_TAC[REAL_MUL_RZERO];
        MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[TR_ARITH_PLACE_WEIGHT_NONNEG] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_SUPERSET THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ADD_LID; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  (* the two vectors *)
  REMOVE_THEN "boxes" (MP_TAC o SPECL
   [`sx:(A->bool)->bool`; `b1:(A->bool)->A#A`; `b2:(A->bool)->A#A`;
    `w1:(A->bool)->real`; `w2:(A->bool)->real`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A#A` (X_CHOOSE_THEN `y:A#A`
   (X_CHOOSE_THEN `M1:real` (X_CHOOSE_THEN `M2:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `?(z:A#A) M.
        FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
        ~(z = (ring_0 k,ring_0 k)) /\
        (!P. P IN tr_arith_fin_place k /\ ~(P IN sx)
             ==> tr_arith_fin_place_abv k P (FST z) <= &1 /\
                 tr_arith_fin_place_abv k P (SND z) <= &1) /\
        (!P. P IN sx
             ==> ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
                         tr_arith_fin_place_abv k P c1 <= exp(w1 P) /\
                         tr_arith_fin_place_abv k P c2 <= exp(w2 P) /\
                         FST z = ring_add k (ring_mul k c1 (FST(b1 P)))
                                            (ring_mul k c2 (FST(b2 P))) /\
                         SND z = ring_add k (ring_mul k c1 (SND(b1 P)))
                                            (ring_mul k c2 (SND(b2 P)))) /\
        &0 < M /\
        (!g. g IN complex_embeddings k
             ==> norm(g(FST z)) <= M /\ norm(g(SND z)) <= M) /\
        log M <= C0 / &2 - m / &2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_REFL];
    ALL_TAC] THEN
  EXISTS_TAC `z:A#A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_0; RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO];
    REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; EXP_LOG; REAL_EXP_MONO_LE]]);;
