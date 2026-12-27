(* ========================================================================= *)
(* The tools of Minkowski's second theorem for O-lattices of rank two (the   *)
(* theorem itself is in Beal/pbeal_x2r.ml).                                  *)
(*                                                                           *)
(* Source: HEIGHT (Absolute spectral height inequalities on the projective   *)
(* line), Section 8.2 (the successive minima).                               *)
(*                                                                           *)
(* Definitions: pbeal_x2_det k x y = x1 y2 - x2 y1 for rows x, y in k^2;     *)
(* pbeal_x2_lat k L (L is an O-submodule of O^2, O the ring of integers of   *)
(* k); pbeal_x2_sup k x g = max |g x1| |g x2| (the sup norm at an            *)
(* embedding).                                                               *)
(*                                                                           *)
(* Results. PBEAL_X2R_GRID1: for every t a set of (t+1)^n integers of k      *)
(* (coefficients 0..t in an integral basis, n = [k:Q]) whose differences     *)
(* have all conjugates at most A t. PBEAL_X2R_PIGEON, PBEAL_X2R_GRID_PIGEON: *)
(* if a finite set R of O^2 meets every class modulo L, then L has a finite  *)
(* subset D with (t+1)^(2n) <= #D #R all of whose conjugates are at most A t *)
(* (the pigeonhole principle on the differences of grid points in one        *)
(* class). PBEAL_X2R_LINE_A: for x <> 0 in L the u in O with (u/a) x in L, a *)
(* a nonzero coordinate of x, form an ideal j containing a, and every point  *)
(* of L on the line of x is (u/a) x with u in j. PBEAL_X2R_LINE_B: there is  *)
(* x' in L on that line with all conjugates at most kap, where kap^n =       *)
(* sqrt|d| N(j) prod_g (sup_g(x)/|g a|) <= sqrt|d| prod_g sup_g(x)           *)
(* (NUMBER_FIELD_IDEAL_MINKOWSKI with the box kap |g a| / sup_g(x)), and L   *)
(* has at most C0 (1 + B^n sqrt|d| / kap^n) points on the line with all      *)
(* conjugates at most B (PBEAL_X2_BOX_COUNT for j). Of general use:          *)
(* PBEAL_X2R_EMB (a complex embedding on products, sums, differences,        *)
(* quotients and ring_of_num; nonvanishing), PBEAL_X2R_OINT (the carrier of  *)
(* ring_of_integers k is closed under the operations of k),                  *)
(* PBEAL_X2R_DISC_GE_1, PBEAL_X2R_SUM_GE_TERM.                               *)
(*                                                                           *)
(* Inputs: Beal/pbeal_x2c.ml (PBEAL_X2_BOX_COUNT, PBEAL_X2_BOX_NORM_LE),     *)
(* ANT/minkowski_theory.ml (NUMBER_FIELD_IDEAL_MINKOWSKI),                   *)
(* ANT/ring_of_integers.ml (RING_OF_INTEGERS_FREE), Library/ring_det.ml      *)
(* (FREE_BASIS_UNIQUE), Library/szemeredi.ml (CARD_PIGEONHOLE),              *)
(* Tensor/tr_arith_gauge_minkowski.ml (loaded here for the files that        *)
(* follow). Used in Beal/pbeal_x2b_a.ml, Beal/pbeal_x2r.ml,                  *)
(* Beal/pbeal_x2b.ml.                                                        *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_x2c.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Tensor/tr_arith_gauge_minkowski.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The determinant of two rows.                                              *)
(* ------------------------------------------------------------------------- *)

let pbeal_x2_det = new_definition
 `pbeal_x2_det (k:A ring) (x:A#A) (y:A#A) =
    ring_sub k (ring_mul k (FST x) (SND y)) (ring_mul k (SND x) (FST y))`;;

let PBEAL_X2R_SUM_GE_TERM = prove
 (`!(s:K->bool) f a.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_DELETE; SUM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The grid: (t+1)^n integers with coefficients 0..t in an integral basis;   *)
(* their differences are bounded by A t at all embeddings.                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2R_GRID1 = prove
 (`!(k:A ring).
        number_field k
        ==> ?A. &1 <= A /\
                !t. ?G. FINITE G /\
                        CARD G = (t + 1) EXP
                                 (extension_degree(subfield_generated k {},k) I) /\
                        G SUBSET ring_carrier(ring_of_integers k) /\
                        !p q g. p IN G /\ q IN G /\ g IN complex_embeddings k
                                ==> norm(g p - g q) <= A * &t`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `!i. i < n ==> (w:num->A) i IN ring_carrier(ring_of_integers k) /\
                  w i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; FREE_BASIS_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `A = &1 + sum (complex_embeddings (k:A ring))
                 (\g. sum {i | i < n} (\i. norm(g((w:num->A) i))))` THEN
  EXISTS_TAC `A:real` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:A ring)
        ==> sum {i | i < n} (\i. norm(g((w:num->A) i))) <= A`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2R_SUM_GE_TERM; SUM_POS_LE; NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN
  ABBREV_TAC
   `cs = {c:num->int | (!i. i IN {i | i < n} ==> c i IN IMAGE (&) (0..t)) /\
                       (!i. ~(i IN {i | i < n}) ==> c i = &0)}` THEN
  ABBREV_TAC
   `pt = \c:num->int.
           ring_sum (ring_of_integers k) {i | i < n}
             (\i. ring_mul (ring_of_integers k) (ring_of_int k (c i))
                           ((w:num->A) i))` THEN
  SUBGOAL_THEN `FINITE(cs:(num->int)->bool) /\ CARD cs = (t + 1) EXP n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN
    SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_IMAGE; FINITE_NUMSEG;
             FINITE_NUMSEG_LT; CARD_NUMSEG_LT; CARD_IMAGE_INJ; INT_OF_NUM_EQ;
             CARD_NUMSEG; SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN cs /\ d IN cs /\ (pt:(num->int)->A) c = pt d ==> c = d`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN EXPAND_TAC "pt" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < n` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`ring_of_int (k:A ring)`; `integer_ring`; `ring_of_integers (k:A ring)`;
      `n:num`; `w:num->A`; `c:num->int`; `d:num->int`] FREE_BASIS_UNIQUE) THEN
    ASM_SMT_TAC[INTEGER_RING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c g. g IN complex_embeddings (k:A ring)
          ==> g((pt:(num->int)->A) c) =
              vsum {i | i < n} (\i. Cx(real_of_int(c i)) * g((w:num->A) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pt" THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RING_OF_INTEGERS o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_MUL; RING_OF_INTEGERS_SUBRING;
       RING_OF_INT_IN_RING_OF_INTEGERS];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; RING_MUL; RING_OF_INT;
                   FINITE_NUMSEG_LT; IN_ELIM_THM]) THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[VSUM_EQ; o_THM;
      RING_HOMOMORPHISM_MUL; RING_OF_INT; RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT;
      COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (pt:(num->int)->A) cs` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_SUM];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
    TRANS_TAC REAL_LE_TRANS `sum {i | i < n} (\i. &t * norm((g:A->complex)(w i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL; GSYM CX_SUB;
                  COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      UNDISCH_TAC `(c:num->int) IN cs` THEN UNDISCH_TAC `(d:num->int) IN cs` THEN
      EXPAND_TAC "cs" THEN ASM_SMT_TAC[IN_IMAGE; IN_NUMSEG];
      REWRITE_TAC[SUM_LMUL] THEN ASM_SMT_TAC[REAL_LE_RMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* O-submodules of O^2 and the pigeonhole principle for a finite set of      *)
(* representatives.                                                          *)
(* ------------------------------------------------------------------------- *)

let pbeal_x2_lat = new_definition
 `pbeal_x2_lat (k:A ring) (L:A#A->bool) <=>
        (!x. x IN L
             ==> FST x IN ring_carrier(ring_of_integers k) /\
                 SND x IN ring_carrier(ring_of_integers k)) /\
        (!x y. x IN L /\ y IN L
               ==> (ring_add k (FST x) (FST y),
                    ring_add k (SND x) (SND y)) IN L) /\
        (!a x. a IN ring_carrier(ring_of_integers k) /\ x IN L
               ==> (ring_mul k a (FST x),ring_mul k a (SND x)) IN L)`;;

let PBEAL_X2R_LAT_CARRIER = prove
 (`!(k:A ring) L x.
        pbeal_x2_lat k L /\ x IN L
        ==> FST x IN ring_carrier(ring_of_integers k) /\
            SND x IN ring_carrier(ring_of_integers k) /\
            FST x IN ring_carrier k /\ SND x IN ring_carrier k`,
  ASM_SMT_TAC[pbeal_x2_lat; RING_OF_INTEGERS_SUBSET]);;

let PBEAL_X2R_LAT_SUB = prove
 (`!(k:A ring) L x y.
        pbeal_x2_lat k L /\ x IN L /\ y IN L
        ==> (ring_sub k (FST x) (FST y),ring_sub k (SND x) (SND y)) IN L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X2R_LAT_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A#A->bool`; `y:A#A`] PBEAL_X2R_LAT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [pbeal_x2_lat]) THEN
  SUBGOAL_THEN
   `ring_neg k (ring_1 k:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_1; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_neg k (ring_1 k:A)`; `y:A#A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:A#A`;
    `(ring_mul k (ring_neg k (ring_1 k)) (FST(y:A#A)),
      ring_mul k (ring_neg k (ring_1 k)) (SND y)):A#A`]) THEN
  ASM_SIMP_TAC[RING_RULE
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r
    ==> ring_add r a (ring_mul r (ring_neg r (ring_1 r)) b) = ring_sub r a b`]);;

let PBEAL_X2R_SUB_CANCEL = RING_RULE
 `!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_sub r a c = ring_sub r b c
        ==> a = b`;;

let PBEAL_X2R_PIGEON = prove
 (`!(k:A ring) L R G.
        number_field k /\ pbeal_x2_lat k L /\ FINITE R /\
        (!r. r IN R
             ==> FST r IN ring_carrier(ring_of_integers k) /\
                 SND r IN ring_carrier(ring_of_integers k)) /\
        (!x1 x2. x1 IN ring_carrier(ring_of_integers k) /\
                 x2 IN ring_carrier(ring_of_integers k)
                 ==> ?r. r IN R /\
                         (ring_sub k x1 (FST r),ring_sub k x2 (SND r)) IN L) /\
        FINITE G /\ G SUBSET ring_carrier(ring_of_integers k) /\ ~(G = {})
        ==> ?D. FINITE D /\ D SUBSET L /\
                CARD G * CARD G <= CARD D * CARD R /\
                !y. y IN D
                    ==> ?p1 p2 q1 q2.
                          p1 IN G /\ p2 IN G /\ q1 IN G /\ q2 IN G /\
                          y = (ring_sub k p1 q1,ring_sub k p2 q2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep. !p:A#A. p IN G CROSS G
                  ==> rep p IN R /\
                      (ring_sub k (FST p) (FST(rep p)),
                       ring_sub k (SND p) (SND(rep p))) IN L`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[IN_CROSS];
    ALL_TAC] THEN
  ABBREV_TAC `X:A#A->bool = G CROSS G` THEN
  SUBGOAL_THEN `FINITE(X:A#A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(R:A#A->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r:A#A. r IN R /\
            CARD(X:A#A->bool) <= CARD {p | p IN X /\ rep p = r} * CARD(R:A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rep:A#A->A#A`; `X:A#A->bool`; `R:A#A->bool`]
      CARD_PIGEONHOLE) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN MESON_TAC[MULT_SYM];
    ALL_TAC] THEN
  ABBREV_TAC `F0 = {p:A#A | p IN X /\ rep p = (r:A#A)}` THEN
  SUBGOAL_THEN `FINITE(F0:A#A->bool) /\ F0 SUBSET X` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `?p0:A#A. p0 IN F0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MULT_EQ_0; CARD_EQ_0; CARD_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN F0
            ==> FST p IN G /\ SND p IN G /\
                FST p IN ring_carrier k /\ SND p IN ring_carrier k /\
                rep p = (r:A#A) /\
                (ring_sub k (FST p) (FST r),ring_sub k (SND p) (SND r)) IN L`
  ASSUME_TAC THENL
   [EXPAND_TAC "F0" THEN ASM_SMT_TAC[IN_CROSS];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\p:A#A. (ring_sub k (FST p) (FST(p0:A#A)),
                    ring_sub k (SND p) (SND p0))) F0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `p:A#A` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:A#A->bool`;
      `(ring_sub k (FST(p:A#A)) (FST(r:A#A)),ring_sub k (SND p) (SND r)):A#A`;
      `(ring_sub k (FST(p0:A#A)) (FST(r:A#A)),ring_sub k (SND p0) (SND r)):A#A`]
     PBEAL_X2R_LAT_SUB) THEN
    ASM_SIMP_TAC[RING_RULE
     `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
      ==> ring_sub r (ring_sub r a c) (ring_sub r b c) = ring_sub r a b`];
    ASM_SMT_TAC[CARD_IMAGE_INJ; PBEAL_X2R_SUB_CANCEL; CARD_CROSS];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Embeddings, lines, real arithmetic.                                       *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2R_EMB = prove
 (`!(k:A ring) g.
        number_field k /\ g IN complex_embeddings k
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_mul k x y) = g x * g y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_add k x y) = g x + g y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_sub k x y) = g x - g y) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> g(ring_div k x y) = g x / g y) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(g x = Cx(&0))) /\
            (!m. g(ring_of_num k m) = Cx(&m)) /\
            g(ring_0 k) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES; RING_HOMOMORPHISM_ADD;
    RING_HOMOMORPHISM_SUB; COMPLEX_RING_SUB; FIELD_HOMOMORPHISM_DIV; COMPLEX_RING_DIV;
    TR_ARITH_HOM_NONZERO; FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RING_OF_NUM; COMPLEX_RING_OF_NUM;
    RING_HOMOMORPHISM_0]);;

let PBEAL_X2R_LINE_ALG1 = prove
 (`!(f:A ring) x1 x2 y1 y2.
        field f /\ x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        y1 IN ring_carrier f /\ y2 IN ring_carrier f /\ ~(x1 = ring_0 f) /\
        ring_sub f (ring_mul f x1 y2) (ring_mul f x2 y1) = ring_0 f
        ==> y1 = ring_mul f (ring_div f y1 x1) x1 /\
            y2 = ring_mul f (ring_div f y1 x1) x2`,
  FIELD_TAC);;

let PBEAL_X2R_LINE_ALG2 = prove
 (`!(f:A ring) x1 x2 y1 y2.
        field f /\ x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        y1 IN ring_carrier f /\ y2 IN ring_carrier f /\ ~(x2 = ring_0 f) /\
        ring_sub f (ring_mul f x1 y2) (ring_mul f x2 y1) = ring_0 f
        ==> y1 = ring_mul f (ring_div f y2 x2) x1 /\
            y2 = ring_mul f (ring_div f y2 x2) x2`,
  FIELD_TAC);;

let PBEAL_X2R_DIV_REFL_MUL = prove
 (`!(f:A ring) a x.
        field f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        ~(a = ring_0 f)
        ==> ring_mul f (ring_div f a a) x = x`,
  FIELD_TAC);;

let PBEAL_X2R_VEC_ID = prove
 (`!(r:A ring) u v c i x.
        u IN ring_carrier r /\ v IN ring_carrier r /\ c IN ring_carrier r /\
        i IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r (ring_0 r) i) x = ring_mul r (ring_0 r) x /\
            ring_mul r (ring_mul r (ring_neg r u) i) x =
            ring_mul r (ring_neg r (ring_1 r)) (ring_mul r (ring_mul r u i) x) /\
            ring_mul r (ring_mul r (ring_add r u v) i) x =
            ring_add r (ring_mul r (ring_mul r u i) x)
                       (ring_mul r (ring_mul r v i) x) /\
            ring_mul r (ring_mul r (ring_mul r c u) i) x =
            ring_mul r c (ring_mul r (ring_mul r u i) x)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let PBEAL_X2R_DET_SCALE = prove
 (`!(r:A ring) t x1 x2 y1 y2.
        t IN ring_carrier r /\ x1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_mul r t x1) y2)
                       (ring_mul r (ring_mul r t x2) y1) =
            ring_mul r t (ring_sub r (ring_mul r x1 y2) (ring_mul r x2 y1))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let PBEAL_X2R_REAL1 = prove
 (`!ns na nx v kap.
        &0 < na /\ &0 < nx /\ &0 <= v /\ v <= nx /\ &0 <= ns /\
        ns <= kap * (na / nx)
        ==> ns / na * v <= kap`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns * v <= (kap * (na / nx)) * nx` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < nx ==> (kap * (na / nx)) * nx = kap * na`;
               REAL_ARITH `ns / na * v = (ns * v) / na`; REAL_LE_LDIV_EQ]);;

let PBEAL_X2R_REAL2 = prove
 (`!nu na v1 v2 B.
        &0 < na /\ &0 < max v1 v2 /\
        nu / na * v1 <= B /\ nu / na * v2 <= B
        ==> nu <= B * (na / max v1 v2)`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The ideal of a line.                                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2R_OINT = prove
 (`!(k:A ring).
        ring_0 k IN ring_carrier(ring_of_integers k) /\
        ring_1 k IN ring_carrier(ring_of_integers k) /\
        (!u. u IN ring_carrier(ring_of_integers k)
             ==> ring_neg k u IN ring_carrier(ring_of_integers k)) /\
        (!u v. u IN ring_carrier(ring_of_integers k) /\
               v IN ring_carrier(ring_of_integers k)
               ==> ring_add k u v IN ring_carrier(ring_of_integers k) /\
                   ring_sub k u v IN ring_carrier(ring_of_integers k) /\
                   ring_mul k u v IN ring_carrier(ring_of_integers k)) /\
        (!u. u IN ring_carrier(ring_of_integers k) ==> u IN ring_carrier k) /\
        (!m. ring_of_num k m IN ring_carrier(ring_of_integers k))`,
  ASM_SMT_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_SUB; RING_MUL; RING_OF_NUM;
    RING_OF_INTEGERS_SUBSET; RING_OF_INTEGERS]);;

let PBEAL_X2R_LAT_ADD = prove
 (`!(k:A ring) L x y.
        pbeal_x2_lat k L /\ x IN L /\ y IN L
        ==> (ring_add k (FST x) (FST y),ring_add k (SND x) (SND y)) IN L`,
  REWRITE_TAC[pbeal_x2_lat] THEN MESON_TAC[]);;

let PBEAL_X2R_LAT_MUL = prove
 (`!(k:A ring) L a x.
        pbeal_x2_lat k L /\ a IN ring_carrier(ring_of_integers k) /\ x IN L
        ==> (ring_mul k a (FST x),ring_mul k a (SND x)) IN L`,
  REWRITE_TAC[pbeal_x2_lat] THEN MESON_TAC[]);;

let PBEAL_X2R_LINE_IDEAL = prove
 (`!(k:A ring) L x a.
        number_field k /\ pbeal_x2_lat k L /\ x IN L /\ a IN ring_carrier k
        ==> ring_ideal (ring_of_integers k)
              {u | u IN ring_carrier(ring_of_integers k) /\
                   (ring_mul k (ring_div k u a) (FST x),
                    ring_mul k (ring_div k u a) (SND x)) IN L}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X2R_LAT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  ABBREV_TAC `i = ring_inv k (a:A)` THEN
  SUBGOAL_THEN `(i:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_ideal; IN_ELIM_THM; SUBSET; RING_OF_INTEGERS; ring_div] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[PBEAL_X2R_LAT_MUL; PBEAL_X2R_VEC_ID];
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:A#A->bool`; `ring_neg k (ring_1 k):A`;
      `(ring_mul k (ring_mul k u i) (FST(x:A#A)),
        ring_mul k (ring_mul k u i) (SND x)):A#A`] PBEAL_X2R_LAT_MUL) THEN
    ASM_SIMP_TAC[PBEAL_X2R_VEC_ID];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:A#A->bool`;
      `(ring_mul k (ring_mul k u i) (FST(x:A#A)),
        ring_mul k (ring_mul k u i) (SND x)):A#A`;
      `(ring_mul k (ring_mul k v i) (FST(x:A#A)),
        ring_mul k (ring_mul k v i) (SND x)):A#A`] PBEAL_X2R_LAT_ADD) THEN
    ASM_SIMP_TAC[PBEAL_X2R_VEC_ID];
    MAP_EVERY X_GEN_TAC [`c:A`; `u:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:A#A->bool`; `c:A`;
      `(ring_mul k (ring_mul k u i) (FST(x:A#A)),
        ring_mul k (ring_mul k u i) (SND x)):A#A`] PBEAL_X2R_LAT_MUL) THEN
    ASM_SIMP_TAC[PBEAL_X2R_VEC_ID]]);;

let PBEAL_X2R_LINE_A = prove
 (`!(k:A ring) L x.
        number_field k /\ pbeal_x2_lat k L /\ x IN L /\
        ~(x = (ring_0 k,ring_0 k))
        ==> ?a j. a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
                  (a = FST x \/ a = SND x) /\
                  ring_ideal (ring_of_integers k) j /\ a IN j /\
                  (!u. u IN j
                       ==> (ring_mul k (ring_div k u a) (FST x),
                            ring_mul k (ring_div k u a) (SND x)) IN L) /\
                  (!y. y IN L /\ pbeal_x2_det k x y = ring_0 k
                       ==> ?u. u IN j /\
                               FST y = ring_mul k (ring_div k u a) (FST x) /\
                               SND y = ring_mul k (ring_div k u a) (SND x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k) /\ a IN ring_carrier k /\
          ~(a = ring_0 k) /\
          (!y. y IN L /\ pbeal_x2_det k x y = ring_0 k
               ==> ?u. u IN ring_carrier(ring_of_integers k) /\
                       FST y = ring_mul k (ring_div k u a) (FST x) /\
                       SND y = ring_mul k (ring_div k u a) (SND(x:A#A)))
          ==> ?j. ring_ideal (ring_of_integers k) j /\ a IN j /\
                  (!u. u IN j
                       ==> (ring_mul k (ring_div k u a) (FST x),
                            ring_mul k (ring_div k u a) (SND x)) IN L) /\
                  (!y. y IN L /\ pbeal_x2_det k x y = ring_0 k
                       ==> ?u. u IN j /\
                               FST y = ring_mul k (ring_div k u a) (FST x) /\
                               SND y = ring_mul k (ring_div k u a) (SND x))`
  (LABEL_TAC "ideal") THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    EXISTS_TAC
     `{u:A | u IN ring_carrier(ring_of_integers k) /\
             (ring_mul k (ring_div k u a) (FST(x:A#A)),
              ring_mul k (ring_div k u a) (SND x)) IN L}` THEN
    ASM_SIMP_TAC[PBEAL_X2R_LINE_IDEAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[PBEAL_X2R_DIV_REFL_MUL; PBEAL_X2R_LAT_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[pbeal_x2_det; PBEAL_X2R_LAT_CARRIER; PBEAL_X2R_LINE_ALG1; PBEAL_X2R_LINE_ALG2]);;

(* ------------------------------------------------------------------------- *)
(* A short vector on the line of x and the count of the lattice points on    *)
(* that line (NUMBER_FIELD_IDEAL_MINKOWSKI, PBEAL_X2_BOX_COUNT).             *)
(* ------------------------------------------------------------------------- *)

let pbeal_x2_sup = new_definition
 `pbeal_x2_sup (k:A ring) (x:A#A) (g:A->complex) =
        max (norm(g(FST x))) (norm(g(SND x)))`;;

let PBEAL_X2R_DISC_GE_1 = prove
 (`!(k:A ring). number_field k
                ==> &1 <= abs(real_of_int(number_field_discriminant k))`,
  ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_NONZERO]);;

let PBEAL_X2R_LINE_B = prove
 (`!(k:A ring).
        number_field k
        ==> ?C0. &1 <= C0 /\
                 !L x. pbeal_x2_lat k L /\ x IN L /\ ~(x = (ring_0 k,ring_0 k))
                       ==> ?x' kap.
                             x' IN L /\ &0 < kap /\
                             (!g. g IN complex_embeddings k
                                  ==> norm(g(FST x')) <= kap /\
                                      norm(g(SND x')) <= kap) /\
                             kap pow (extension_degree(subfield_generated k {},k) I) <=
                             sqrt(abs(real_of_int(number_field_discriminant k))) *
                             product (complex_embeddings k) (pbeal_x2_sup k x) /\
                             !B. &0 < B
                                 ==> FINITE {y | y IN L /\
                                                 pbeal_x2_det k x' y = ring_0 k /\
                                                 !g. g IN complex_embeddings k
                                                     ==> norm(g(FST y)) <= B /\
                                                         norm(g(SND y)) <= B} /\
                                     &(CARD {y | y IN L /\
                                                 pbeal_x2_det k x' y = ring_0 k /\
                                                 !g. g IN complex_embeddings k
                                                     ==> norm(g(FST y)) <= B /\
                                                         norm(g(SND y)) <= B})
                                     <= C0 *
                                        (&1 +
                                         B pow (extension_degree(subfield_generated k {},k) I) *
                                         sqrt(abs(real_of_int(number_field_discriminant k))) /
                                         kap pow (extension_degree(subfield_generated k {},k) I))`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `C1:real` (LABEL_TAC "box") o
    MATCH_MP PBEAL_X2_BOX_COUNT) THEN
  EXISTS_TAC `abs C1 + &1` THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(SPEC_ALL PBEAL_X2R_OINT) THEN
  MP_TAC(SPEC_ALL PBEAL_X2R_LAT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X2R_LINE_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `j:A->bool` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "aeq") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "online"))))))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:A ring)
        ==> &0 < norm(g(a:A)) /\ norm(g a) <= pbeal_x2_sup k x g /\
            &0 < pbeal_x2_sup k x g /\
            norm(g(FST x)) <= pbeal_x2_sup k x g /\
            norm(g(SND x)) <= pbeal_x2_sup k x g`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_X2R_EMB; COMPLEX_NORM_NZ; pbeal_x2_sup];
    ALL_TAC] THEN
  ABBREV_TAC `sd = sqrt(abs(real_of_int(number_field_discriminant (k:A ring))))` THEN
  SUBGOAL_THEN `&0 < sd` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LT; PBEAL_X2R_DISC_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(j = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Nj = &(ideal_norm (ring_of_integers k) (j:A->bool))` THEN
  SUBGOAL_THEN `&1 <= Nj` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_NORM_POS; RING_OF_INTEGERS_FINITE_QUOTIENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. u IN j ==> u IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < product (complex_embeddings (k:A ring)) (pbeal_x2_sup k x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings (k:A ring))
            (\g. norm(g(a:A)) / pbeal_x2_sup k x g) *
    product (complex_embeddings k) (pbeal_x2_sup k x) =
    product (complex_embeddings k) (\g. norm(g a))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_DIV; ETA_AX; REAL_DIV_RMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q = product (complex_embeddings (k:A ring))
                (\g. norm(g(a:A)) / pbeal_x2_sup k x g)` THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_POS_LT; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Nj <= Q * product (complex_embeddings (k:A ring)) (pbeal_x2_sup k x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `j:A->bool`; `a:A`] PBEAL_X2_BOX_NORM_LE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `D = sd * Nj / Q` THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `kap = exp(log D / &n)` THEN
  SUBGOAL_THEN `&0 < kap /\ kap pow n = D` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_N; REAL_DIV_LMUL; EXP_LOG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `j:A->bool`;
    `\g:A->complex. kap * (norm(g(a:A)) / pbeal_x2_sup k x g)`]
   NUMBER_FIELD_IDEAL_MINKOWSKI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
      ASM_SMT_TAC[pbeal_x2_sup];
      ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST] THEN
      UNDISCH_TAC `sd * Nj / Q = D` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < Q` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (s:A) a IN ring_carrier k /\ ~(ring_div k s a = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DIV; ring_div; FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC `(ring_mul k (ring_div k s a) (FST(x:A#A)),
               ring_mul k (ring_div k s a) (SND x)):A#A` THEN
  EXISTS_TAC `kap:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[PBEAL_X2R_EMB; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; PBEAL_X2R_REAL1; NORM_POS_LE];
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `Y = {y:A#A | y IN L /\
                 pbeal_x2_det k (ring_mul k (ring_div k s a) (FST(x:A#A)),
                                 ring_mul k (ring_div k s a) (SND x)) y = ring_0 k /\
                 !g. g IN complex_embeddings k
                     ==> norm(g(FST y)) <= B /\ norm(g(SND y)) <= B}` THEN
  ABBREV_TAC
   `U = {u:A | u IN j /\
               !g. g IN complex_embeddings k
                   ==> norm(g u) <= B * (norm(g(a:A)) / pbeal_x2_sup k x g)}` THEN
  REMOVE_THEN "box" (MP_TAC o SPECL
   [`j:A->bool`;
    `\g:A->complex. B * (norm(g(a:A)) / pbeal_x2_sup k x g)`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Y:A#A->bool) SUBSET
    IMAGE (\u:A. (ring_mul k (ring_div k u a) (FST(x:A#A)),
                  ring_mul k (ring_div k u a) (SND x))) U`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:A#A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "det") ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `L:A#A->bool`; `y:A#A`] PBEAL_X2R_LAT_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `pbeal_x2_det k (x:A#A) y = ring_0 k` ASSUME_TAC THENL
     [REMOVE_THEN "det" MP_TAC THEN ASM_SIMP_TAC[pbeal_x2_det; PBEAL_X2R_DET_SCALE; FIELD_MUL_EQ_0;
        RING_SUB; RING_MUL];
      ALL_TAC] THEN
    REMOVE_THEN "online" (MP_TAC o SPEC `y:A#A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN
    (CONJ_TAC THENL
      [ASM_SMT_TAC[];
       ALL_TAC]) THEN
    EXPAND_TAC "U" THEN ASM_SMT_TAC[PBEAL_X2R_EMB; RING_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_DIV;
      pbeal_x2_sup; PBEAL_X2R_REAL2];
    ALL_TAC] THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE]; ALL_TAC]) THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(U:A->bool))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_LE; LE_TRANS; CARD_SUBSET; CARD_IMAGE_LE; FINITE_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_LE_TRANS)) THEN
  SUBGOAL_THEN `(B pow n * Q) / Nj = B pow n * sd / D` SUBST1_TAC THENL
   [UNDISCH_TAC `sd * Nj / Q = D` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REAL_FIELD
     `&0 < Q /\ &0 < Nj /\ &0 < sd
      ==> (b * Q) / Nj = b * sd / (sd * Nj / Q)`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_POW_LE; REAL_LE_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The grid and the pigeonhole principle together.                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X2R_POW_GE = prove
 (`!n N. ~(n = 0)
         ==> &(N + 1) <= &(N + 1) pow n /\ &1 <= &(N + 1) pow n /\
             &(N + 1) <= &(N + 1) pow n * &(N + 1) pow n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&(N + 1) <= &(N + 1) pow n /\ &1 <= &(N + 1) pow n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MONO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS]);;

let PBEAL_X2R_GRID_PIGEON = prove
 (`!(k:A ring).
        number_field k
        ==> ?A. &1 <= A /\
                !L R t.
                    pbeal_x2_lat k L /\ FINITE R /\
                    (!r. r IN R
                         ==> FST r IN ring_carrier(ring_of_integers k) /\
                             SND r IN ring_carrier(ring_of_integers k)) /\
                    (!x1 x2. x1 IN ring_carrier(ring_of_integers k) /\
                             x2 IN ring_carrier(ring_of_integers k)
                             ==> ?r. r IN R /\
                                     (ring_sub k x1 (FST r),
                                      ring_sub k x2 (SND r)) IN L)
                    ==> ?D. FINITE D /\ D SUBSET L /\
                            &(t + 1) pow
                            (extension_degree(subfield_generated k {},k) I) *
                            &(t + 1) pow
                            (extension_degree(subfield_generated k {},k) I)
                            <= &(CARD D) * &(CARD R) /\
                            !y g. y IN D /\ g IN complex_embeddings k
                                  ==> norm(g(FST y)) <= A * &t /\
                                      norm(g(SND y)) <= A * &t`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "grid")) o
    MATCH_MP PBEAL_X2R_GRID1) THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = extension_degree(subfield_generated (k:A ring) {},k) I` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REMOVE_THEN "grid" (X_CHOOSE_THEN `G1:A->bool` STRIP_ASSUME_TAC o
    SPEC `t:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A#A->bool`; `R:A#A->bool`; `G1:A->bool`]
    PBEAL_X2R_PIGEON) THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE; PBEAL_X2R_EMB;
    RING_OF_INTEGERS_SUBSET; CARD_CLAUSES; EXP_EQ_0]);;
