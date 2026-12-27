(* ========================================================================= *)
(* The number of points of O^b in a Euclidean ball, lower bound with the     *)
(* sharp constant.                                                           *)
(*                                                                           *)
(* For a number field k of degree n with ring of integers O and              *)
(* discriminant d, a point of O^b is a function x:num->A with x j in O for   *)
(* j < b and x j = ring_0 k otherwise; its squared norm is the sum over      *)
(* j < b and over the complex embeddings g of |g(x j)|^2.                    *)
(*  - PBEAL_X4_BALL (the interface): there are C, b0                         *)
(*    such that for b >= b0 and R >= b sqrt b the number of points of        *)
(*    squared norm at most R^2 is at least exp(n b (log(R / sqrt(n b)) +     *)
(*    log(2 pi e)/2) - (b/2) log|d| - C sqrt b).                             *)
(*  - PBEAL_X4_BALL_EXPLICIT: the same with C = 4 sqrt n + log 2.            *)
(*  - PBEAL_X4_BALL_FINITE: the set of these points is finite (so that CARD  *)
(*    is the number of points).                                              *)
(*                                                                           *)
(* PBEAL_X4_BALL serves HEIGHT, Section 7.2 (a large set of short vectors,   *)
(* in the proof of the lemma on alphabets): the paper's                      *)
(* log N >= e b (log(R / sqrt(e b)) + (1/2) log(2 pi exp 1) - D_E / 2) -     *)
(* O(log b), with exp(e b D_E / 2) = |d|^(b/2) the covolume of O^b, in the   *)
(* weaker form with C sqrt b in place of O(log b), under R >= b^(3/2).       *)
(*                                                                           *)
(* Proof (a Gaussian sum and the theta inversion; no ball volume, no         *)
(* Stirling, no measure in variable dimension).                              *)
(* The analytic core is Beal/pbeal_x4b_a.ml: for a symmetric positive        *)
(* definite real matrix A on a finite index set s (pbeal_x4b_pd s A) with    *)
(* D = #s >= 64, diagonal entries at most M and 90 D^2 M <= R^2, some finite *)
(* set U of integer points (pbeal_x4b_lat s) with form Q <= R^2 has          *)
(*   #U >= exp(D (log(R / sqrt D) + log(2 pi e)/2) - log(det A)/2            *)
(*             - 4 sqrt D - log 2)                    (PBEAL_X4B_COUNT).     *)
(* This file applies it to the lattice O^b:                                  *)
(* Part E (copies of a form). For G positive definite on s, the matrix       *)
(* G (FST x) (FST y) [SND x = SND y] on s CROSS t is positive definite       *)
(* (PBEAL_X4B_KRON_PD), its form at m is the sum over j in t of the form of  *)
(* G at m(.,j) (PBEAL_X4B_KRON_QF), and its determinant is (det G)^#t        *)
(* (PBEAL_X4B_KRON_DET, from RING_DET_KRONECKER and RING_DET_I).             *)
(* Part F (the Gram matrix). For an integral basis w (RING_OF_INTEGERS_FREE) *)
(* put G i j = sum over the embeddings g of Re(cnj(g(w i)) g(w j))           *)
(* (pbeal_x4b_gram k w). Its form at a real vector x is the sum over g of    *)
(* |sum_i x_i g(w i)|^2 (PBEAL_X4B_GRAM_QF); it is positive definite         *)
(* (PBEAL_X4B_GRAM_PD: a null vector would be a dependence of the columns of *)
(* the matrix (e_l(w i)), whose determinant has square d <> 0:               *)
(* NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS, NUMBER_FIELD_DISCRIMINANT_NONZERO,  *)
(* RING_DET_DEPENDENT_COLUMNS); and det G = |d| (PBEAL_X4B_GRAM_DET): the    *)
(* sum over g of cnj(g(u)) g(v) is real because the embeddings are permuted  *)
(* by conjugation (PBEAL_X4B_GRAM_REAL: COMPLEX_EMBEDDINGS_CNJ,              *)
(* COMPLEX_EMBEDDINGS_CNJ_CNJ), so Cx o G is the product of the conjugate    *)
(* transpose of (e_l(w i)) with (e_l(w i)), and Cx(det G) = cnj(det) det =   *)
(* |det|^2 = |d| (RING_DET_MUL, RING_DET_TRANSP, RING_DET_HOMOMORPHISM for   *)
(* cnj and for Cx).                                                          *)
(* Part G (points). For an integer point m of {i | i < n} CROSS {j | j < b}  *)
(* the point x j = sum over i < n of m(i,j) w i for j < b, ring_0 k          *)
(* otherwise (pbeal_x4b_vec k w n b m), lies in O^b (PBEAL_X4B_VEC_IN),      *)
(* has g(x j) = sum_i m(i,j) g(w i) (PBEAL_X4B_VEC_EMBED), so its squared    *)
(* norm is the form of Part E for the Gram matrix at m                       *)
(* (PBEAL_X4B_VEC_NORM), and m |-> x is injective (PBEAL_X4B_VEC_INJ, by     *)
(* the positive definiteness).                                               *)
(* Assembly (PBEAL_X4_BALL_EXPLICIT). With M a bound for the diagonal of the *)
(* Gram matrix and b0 = N + 64, where 90 n^2 M <= N: for b >= b0 and         *)
(* R >= b sqrt b the index set has D = n b >= 64 elements and 90 D^2 M <=    *)
(* b^3 <= R^2; the determinant is |d|^b; the image of U under m |-> x is a   *)
(* subset of the set of the statement with #U elements; and                  *)
(* 4 sqrt(n b) + log 2 <= (4 sqrt n + log 2) sqrt b.                         *)
(* The analytic core uses no triangular decomposition (the induction with    *)
(* the Schur complement of Beal/pbeal_x4b_a.ml takes its place); the error   *)
(* of the Gaussian sum per variable is the crude be * pivot; the count       *)
(* loses 4 sqrt D + log 2 in the exponent.                                   *)
(*                                                                           *)
(* The constants pbeal_x4b_gram, pbeal_x4b_vec (and those of                 *)
(* Beal/pbeal_x4b_a.ml) are internal to these two files.                     *)
(* Inputs: Beal/pbeal_x4b_a.ml, Library/ring_det.ml (ring_det, free_basis),  *)
(* ANT/infinite_places.ml, ANT/complex_embeddings.ml,                        *)
(* ANT/ring_of_integers.ml, ANT/discriminant.ml, ANT/linear_forms.ml,        *)
(* Multivariate/complex_ring.ml.                                             *)
(*                                                                           *)
(* Overload priority: prioritize_real, then prioritize_num (numerals are     *)
(* natural numbers unless the context forces reals).                         *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Library/ring_det.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/infinite_places.ml";;
needs "Beal/pbeal_x4b_a.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Part E. Copies of a positive definite form: on s CROSS t the matrix       *)
(* G (FST x) (FST y) [SND x = SND y] is positive definite, its form is the   *)
(* sum over t of the forms of G, and its determinant is (det G)^#t.          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4B_SUM_CROSS = prove
 (`!(s:K->bool) (t:L->bool) (f:K#L->real).
        FINITE s /\ FINITE t
        ==> sum (s CROSS t) f = sum s (\i. sum t (\j. f(i,j)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; CROSS] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let PBEAL_X4B_PD_POS_LE = prove
 (`!(s:K->bool) A x. pbeal_x4b_pd s A ==> &0 <= pbeal_x4b_qf s A x`,
  ASM_SMT_TAC[pbeal_x4b_pd; pbeal_x4b_qf; QUADRATIC_FORM_POS_LE]);;

let PBEAL_X4B_KRON_QF_KRON = prove
 (`!(j:L) j' a b c.
      (a * (if j = j' then &1 else &0)) * b * c =
      if j' = j then a * b * c else &0`,
  ASM_SMT_TAC[]);;

let PBEAL_X4B_KRON_QF_DELTA = prove
 (`!(t:L->bool) a (f:L->real).
      sum t (\x. if x = a then f x else &0) = if a IN t then f a else &0`,
  ASM_SMT_TAC[SUM_DELTA; SUM_EQ]);;

let PBEAL_X4B_KRON_QF = prove
 (`!(s:K->bool) (t:L->bool) (G:K->K->real) (m:K#L->real).
        FINITE s /\ FINITE t
        ==> pbeal_x4b_qf (s CROSS t)
              (\x y. G (FST x) (FST y) *
                     (if SND x = SND y then &1 else &0)) m =
            sum t (\j. pbeal_x4b_qf s G (\i. m(i,j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_x4b_qf] THEN
  ASM_SIMP_TAC[PBEAL_X4B_SUM_CROSS] THEN REWRITE_TAC[PBEAL_X4B_KRON_QF_KRON] THEN
  TRANS_TAC EQ_TRANS
   `sum s (\i:K. sum t (\j:L. sum s (\i':K.
        (G:K->K->real) i i' * (m:K#L->real)(i,j) * m(i',j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i':K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[PBEAL_X4B_KRON_QF_DELTA];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[]]);;

let PBEAL_X4B_KRON_PD = prove
 (`!(s:K->bool) (t:L->bool) (G:K->K->real).
        FINITE s /\ FINITE t /\ pbeal_x4b_pd s G
        ==> pbeal_x4b_pd (s CROSS t)
              (\x y. G (FST x) (FST y) *
                     (if SND x = SND y then &1 else &0))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [pbeal_x4b_pd] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_CROSS; pbeal_x4b_pd];
    ALL_TAC] THEN
  X_GEN_TAC `m:K#L->real` THEN REWRITE_TAC[EXISTS_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:K` (X_CHOOSE_THEN `j0:L`
    STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[PBEAL_X4B_KRON_QF] THEN
  ASM_SMT_TAC[SUM_POS_LT; PBEAL_X4B_PD_POS_LE; pbeal_x4b_pd]);;

let PBEAL_X4B_KRON_DET = prove
 (`!(s:K->bool) (t:L->bool) (G:K->K->real).
        FINITE s /\ FINITE t
        ==> ring_det real_ring (s CROSS t)
              (\x y. G (FST x) (FST y) *
                     (if SND x = SND y then &1 else &0)) =
            ring_det real_ring s G pow (CARD t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`real_ring`; `s:K->bool`; `t:L->bool`; `G:K->K->real`;
    `\(i:L) (j:L). if i = j then ring_1 real_ring else ring_0 real_ring`]
   RING_DET_KRONECKER) THEN
  ASM_SIMP_TAC[RING_DET_I; REAL_RING_CLAUSES; IN_UNIV; REAL_RING_POW; REAL_POW_ONE;
    REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Part F. The Gram matrix of an integral basis w of a number field k for    *)
(* the form sum over the embeddings g of |g(x)|^2: it is positive definite   *)
(* and its determinant is |d_k|.                                             *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4B_NORM_LINCOMB = prove
 (`!(s:K->bool) (u:K->complex) (x:K->real).
        FINITE s
        ==> norm(vsum s (\i. Cx(x i) * u i)) pow 2 =
            sum s (\i. sum s (\j. Re(cnj(u i) * u j) * x i * x j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z. norm z pow 2 = Re(cnj z * z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[COMPLEX_SQNORM; complex_mul; RE; RE_CNJ; IM_CNJ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_VSUM; GSYM VSUM_COMPLEX_RMUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  ASM_SIMP_TAC[RE_VSUM] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX;
              COMPLEX_RING `(a * cu) * b * v:complex = a * b * (cu * v)`;
              RE_MUL_CX] THEN
  REAL_ARITH_TAC);;

let pbeal_x4b_gram = new_definition
 `pbeal_x4b_gram (k:A ring) (w:num->A) =
    \i j. sum (complex_embeddings k) (\g. Re(cnj(g(w i)) * g(w j)))`;;

let PBEAL_X4B_GRAM_QF = prove
 (`!(k:A ring) (w:num->A) n (x:num->real).
        number_field k
        ==> pbeal_x4b_qf {i | i < n} (pbeal_x4b_gram k w) x =
            sum (complex_embeddings k)
                (\g. norm(vsum {i | i < n} (\i. Cx(x i) * g(w i))) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  SIMP_TAC[PBEAL_X4B_NORM_LINCOMB; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[pbeal_x4b_qf; pbeal_x4b_gram] THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN
  TRANS_TAC EQ_TRANS
   `sum {i | i < n}
        (\i. sum (complex_embeddings (k:A ring))
                 (\g. sum {j | j < n}
                          (\j. Re(cnj(g((w:num->A) i)) * g(w j)) *
                               x i * x j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let PBEAL_X4B_EMBED_ENUM = prove
 (`!(k:A ring) w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
        ==> ?e. (!l. l < extension_degree (subfield_generated k {},k) I
                     ==> e l IN complex_embeddings k) /\
                (!g. g IN complex_embeddings k
                     ==> ?l. l < extension_degree
                                   (subfield_generated k {},k) I /\
                             e l = g) /\
                (!l l'. l < extension_degree (subfield_generated k {},k) I /\
                        l' < extension_degree (subfield_generated k {},k) I /\
                        e l = e l'
                        ==> l = l') /\
                ring_det complex_ring
                  {i | i < extension_degree (subfield_generated k {},k) I}
                  (\l i. e l (w i)) pow 2 =
                Cx(real_of_int(number_field_discriminant k))`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE_INDEX; NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS]);;

let PBEAL_X4B_GRAM_PD = prove
 (`!(k:A ring) w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
        ==> pbeal_x4b_pd
              {i | i < extension_degree (subfield_generated k {},k) I}
              (pbeal_x4b_gram k w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_EMBED_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[pbeal_x4b_pd] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_x4b_gram] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[complex_mul; RE; RE_CNJ; IM_CNJ];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->real` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[PBEAL_X4B_GRAM_QF] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\g:A->complex.
        norm(vsum {i | i < n} (\i. Cx(x i) * g((w:num->A) i))) pow 2`;
    `complex_embeddings (k:A ring)`] SUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2; REAL_POW_EQ_0; COMPLEX_NORM_ZERO;
                  ARITH_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `{i:num | i < n}`;
    `\l i. (e:num->A->complex) l ((w:num->A) i)`; `\j:num. Cx(x j)`]
   RING_DET_DEPENDENT_COLUMNS) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; INTEGRAL_DOMAIN_COMPLEX_RING;
              FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `i0:num` THEN ASM_REWRITE_TAC[CX_INJ];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(e:num->A->complex) l`) THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[COMPLEX_POW_2; COMPLEX_MUL_LZERO; CX_INJ; NUMBER_FIELD_DISCRIMINANT_NONZERO]]);;

let PBEAL_X4B_GRAM_REAL = prove
 (`!(k:A ring) (u:A) (v:A).
        number_field k /\ u IN ring_carrier k /\ v IN ring_carrier k
        ==> vsum (complex_embeddings k) (\g. cnj(g u) * g v) =
            Cx(sum (complex_embeddings k) (\g. Re(cnj(g u) * g v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_SIMP_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_VSUM; IM_VSUM] THEN
  MATCH_MP_TAC(REAL_ARITH `x = --x ==> x = &0`) THEN
  REWRITE_TAC[GSYM SUM_NEG] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC
   `\g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
  EXISTS_TAC
   `\g:A->complex. RESTRICTION (ring_carrier (k:A ring)) (cnj o g)` THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ; RESTRICTION; o_THM; complex_mul;
    IM; RE_CNJ; IM_CNJ]);;

let PBEAL_X4B_GRAM_DET = prove
 (`!(k:A ring) w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
        ==> ring_det real_ring
              {i | i < extension_degree (subfield_generated k {},k) I}
              (pbeal_x4b_gram k w) =
            abs(real_of_int(number_field_discriminant k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_EMBED_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `dM = ring_det complex_ring {i | i < n}
           (\l i. (e:num->A->complex) l ((w:num->A) i))` THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n
          ==> Cx(pbeal_x4b_gram (k:A ring) w i j) =
              vsum {l | l < n}
                   (\l. cnj((e:num->A->complex) l (w i)) * e l (w j))`
  (LABEL_TAC "A") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[pbeal_x4b_gram; GSYM PBEAL_X4B_GRAM_REAL] THEN
    SUBGOAL_THEN
     `complex_embeddings (k:A ring) =
      IMAGE (e:num->A->complex) {l | l < n}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[VSUM_IMAGE; FINITE_NUMSEG_LT; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det complex_ring {i | i < n}
      (\i j. vsum {l | l < n}
               (\l. cnj((e:num->A->complex) l ((w:num->A) i)) *
                    e l (w j))) =
    cnj dM * dM`
  (LABEL_TAC "B") THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `{i:num | i < n}`;
      `\i l. cnj((e:num->A->complex) l ((w:num->A) i))`;
      `\l j. (e:num->A->complex) l ((w:num->A) j)`] RING_DET_MUL) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG_LT; COMPLEX_RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `{i:num | i < n}`;
      `\l i. cnj((e:num->A->complex) l ((w:num->A) i))`]
     RING_DET_TRANSP) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `complex_ring`; `cnj`; `{i:num | i < n}`;
      `\l i. (e:num->A->complex) l ((w:num->A) i)`]
     RING_DET_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_CNJ; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`real_ring`; `complex_ring`; `Cx`; `{i:num | i < n}`;
    `pbeal_x4b_gram (k:A ring) w`] RING_DET_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_CX; FINITE_NUMSEG_LT; REAL_RING_CLAUSES;
              IN_UNIV] THEN
  ASM_SMT_TAC[RING_DET_EQ; COMPLEX_MUL_CNJ; CX_POW; CX_INJ; COMPLEX_NORM_POW;
    COMPLEX_NORM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Part G. From integer points to points of O^b: for an integral basis w     *)
(* the point of m is x j = sum over i < n of m(i,j) w i (j < b). Its squared *)
(* norm is the value at m of the form of Part E for the Gram matrix of Part  *)
(* F, and m |-> x is injective.                                              *)
(* ------------------------------------------------------------------------- *)

let pbeal_x4b_vec = new_definition
 `pbeal_x4b_vec (k:A ring) (w:num->A) n b (m:num#num->real) =
    \j. if j < b
        then ring_sum k {i | i < n}
               (\i. ring_mul k (ring_of_int k (int_of_real(m(i,j)))) (w i))
        else ring_0 k`;;

let PBEAL_X4B_VEC_IN = prove
 (`!(k:A ring) w n b m j.
        (!i. i < n ==> w i IN ring_carrier(ring_of_integers k)) /\ j < b
        ==> pbeal_x4b_vec k w n b m j IN ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[pbeal_x4b_vec] THEN
  ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; IN_SUBRING_MUL; RING_OF_INTEGERS_SUBRING;
    RING_OF_INT_IN_RING_OF_INTEGERS; RING_SUM]);;

let PBEAL_X4B_VEC_EMBED = prove
 (`!(k:A ring) w n b m g j.
        (!i. i < n ==> w i IN ring_carrier k) /\
        m IN pbeal_x4b_lat ({i | i < n} CROSS {j | j < b}) /\
        g IN complex_embeddings k /\ j < b
        ==> g(pbeal_x4b_vec k w n b m j) =
            vsum {i | i < n} (\i. Cx(m(i,j)) * g(w i))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[pbeal_x4b_vec] THEN
  UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; RING_MUL; RING_OF_INT;
                 FINITE_NUMSEG_LT; IN_ELIM_THM]) THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_RING_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
  UNDISCH_TAC
   `(m:num#num->real) IN
    pbeal_x4b_lat ({i | i < n} CROSS {j | j < b})` THEN
  ASM_SIMP_TAC[pbeal_x4b_lat; IN_ELIM_THM; IN_CROSS]);;

let PBEAL_X4B_VEC_NORM = prove
 (`!(k:A ring) w n b m.
        number_field k /\
        (!i. i < n ==> w i IN ring_carrier k) /\
        m IN pbeal_x4b_lat ({i | i < n} CROSS {j | j < b})
        ==> sum {j | j < b}
                (\j. sum (complex_embeddings k)
                         (\g. norm(g(pbeal_x4b_vec k w n b m j)) pow 2)) =
            pbeal_x4b_qf ({i | i < n} CROSS {j | j < b})
              (\x y. pbeal_x4b_gram k w (FST x) (FST y) *
                     (if SND x = SND y then &1 else &0)) m`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[PBEAL_X4B_KRON_QF; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; ETA_AX] THEN
  ASM_SMT_TAC[PBEAL_X4B_GRAM_QF; SUM_EQ; PBEAL_X4B_VEC_EMBED]);;

let PBEAL_X4B_VEC_INJ = prove
 (`!(k:A ring) w b m m'.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w /\
        m IN pbeal_x4b_lat
               ({i | i < extension_degree (subfield_generated k {},k) I} CROSS
                {j | j < b}) /\
        m' IN pbeal_x4b_lat
               ({i | i < extension_degree (subfield_generated k {},k) I} CROSS
                {j | j < b}) /\
        pbeal_x4b_vec k w
          (extension_degree (subfield_generated k {},k) I) b m =
        pbeal_x4b_vec k w
          (extension_degree (subfield_generated k {},k) I) b m'
        ==> m = m'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GRAM_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i0:num`; `j:num`] THEN
  ASM_CASES_TAC `(i0,j) IN {i:num | i < n} CROSS {j:num | j < b}` THENL
   [ALL_TAC;
    UNDISCH_TAC
     `(m:num#num->real) IN
      pbeal_x4b_lat ({i | i < n} CROSS {j | j < b})` THEN
    UNDISCH_TAC
     `(m':num#num->real) IN
      pbeal_x4b_lat ({i | i < n} CROSS {j | j < b})` THEN
    REWRITE_TAC[pbeal_x4b_lat; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CROSS; IN_ELIM_THM]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `pbeal_x4b_pd {i | i < n} (pbeal_x4b_gram (k:A ring) w)` THEN
  REWRITE_TAC[pbeal_x4b_pd] THEN
  DISCH_THEN(MP_TAC o
    SPEC `\i:num. (m:num#num->real)(i,j) - m'(i,j)` o CONJUNCT2) THEN
  REWRITE_TAC[NOT_IMP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `i0:num` THEN ASM_SIMP_TAC[REAL_SUB_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_X4B_GRAM_QF] THEN
  MATCH_MP_TAC(REAL_ARITH `x = &0 ==> ~(&0 < x)`) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SIMP_TAC[REAL_POW_EQ_0; COMPLEX_NORM_ZERO; ARITH_EQ; CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB;
    FINITE_NUMSEG_LT; COMPLEX_SUB_0] THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_VEC_EMBED) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `n:num`; `b:num`; `m':num#num->real`;
    `g:A->complex`; `j:num`] PBEAL_X4B_VEC_EMBED) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The set of the statement is finite.                                       *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4_BALL_FINITE = prove
 (`!(k:A ring) b R.
        number_field k
        ==> FINITE {x | (!j. j < b ==> x j IN ring_carrier(ring_of_integers k)) /\
                        (!j. ~(j < b) ==> x j = ring_0 k) /\
                        sum {j | j < b}
                            (\j. sum (complex_embeddings k)
                                     (\g. norm(g(x j)) pow 2))
                        <= R pow 2}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
    MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{x:num->A | (!j. j IN {j | j < b}
                     ==> x j IN {y | y IN ring_carrier(ring_of_integers k) /\
                                     !g. g IN complex_embeddings k
                                         ==> norm(g y) <= abs R}) /\
                (!j. ~(j IN {j | j < b}) ==> x j = ring_0 k)}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_FUNSPACE; FINITE_NUMSEG_LT; RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:num->A` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ABS_NORM] THEN
  REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `(s:real) <= r ==> t <= s ==> t <= r`)) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (complex_embeddings (k:A ring)) (\g. norm(g((x:num->A) j)) pow 2)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; REAL_LE_POW_2];
    MP_TAC(ISPECL
     [`{j:num}`; `{j:num | j < b}`;
      `\j. sum (complex_embeddings (k:A ring))
               (\g. norm(g((x:num->A) j)) pow 2)`] SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUM_POS_LE; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The count with the explicit constant C = 4 sqrt n + log 2: the points of  *)
(* a finite set U of integer points of {i | i < n} CROSS {j | j < b} with    *)
(* form at most R^2 (PBEAL_X4B_COUNT for the copies of the Gram matrix, of   *)
(* determinant |d|^b and diagonal at most M) are distinct points of the set  *)
(* of the statement; b0 = N + 64 with 90 n^2 M <= N.                         *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4_BALL_EXPLICIT = prove
 (`!(k:A ring).
        number_field k
        ==> ?b0.
              !b R. b0 <= b /\ &b * sqrt(&b) <= R
                    ==> exp(&(extension_degree(subfield_generated k {},k) I) * &b *
                            (log(R / sqrt(&(extension_degree(subfield_generated k {},k) I) * &b)) +
                             log(&2 * pi * exp(&1)) / &2) -
                            &b / &2 * log(abs(real_of_int(number_field_discriminant k))) -
                            (&4 * sqrt(&(extension_degree(subfield_generated k {},k) I)) +
                             log(&2)) * sqrt(&b))
                        <= &(CARD {x | (!j. j < b ==> x j IN ring_carrier(ring_of_integers k)) /\
                                      (!j. ~(j < b) ==> x j = ring_0 k) /\
                                      sum {j | j < b}
                                          (\j. sum (complex_embeddings k)
                                                   (\g. norm(g(x j)) pow 2))
                                      <= R pow 2})`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GRAM_PD) THEN
  MP_TAC(SPEC_ALL PBEAL_X4B_GRAM_DET) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[int_eq; int_of_num_th] o
    MATCH_MP NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < abs(real_of_int(number_field_discriminant (k:A ring)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i:num. pbeal_x4b_gram (k:A ring) w i i`; `{i:num | i < n}`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `M0:real`) THEN
  MP_TAC(SPEC `&90 * &n pow 2 * abs M0` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + 64` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&64 <= &b /\ &N <= &b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= sqrt(&b) /\ &0 < sqrt(&b)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RSQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < &b * sqrt(&b) /\ (&b * sqrt(&b)) pow 2 = &b * &b pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_MUL; SQRT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&90 * (&n * &b) pow 2 * abs M0 <= R pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&b * sqrt(&b)) pow 2` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `&N * &b pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_MUL; REAL_ARITH
         `&90 * (n2 * b2) * M = (&90 * n2 * M) * b2`] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `{j:num | j < b}`; `pbeal_x4b_gram (k:A ring) w`]
   PBEAL_X4B_KRON_PD) THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `{j:num | j < b}`; `pbeal_x4b_gram (k:A ring) w`]
   PBEAL_X4B_KRON_DET) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{i:num | i < n} CROSS {j:num | j < b}`;
    `\(x:num#num) (y:num#num).
        pbeal_x4b_gram (k:A ring) w (FST x) (FST y) *
        (if SND x = SND y then &1 else &0)`;
    `abs M0`; `R:real`] PBEAL_X4B_COUNT) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT;
               REAL_ABS_POS; GSYM REAL_OF_NUM_MUL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CROSS];
      TRANS_TAC LE_TRANS `1 * b` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(num#num->real)->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(U:(num#num->real)->bool))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `(y:real) <= c ==> x <= y ==> x <= c`)) THEN
    ASM_SIMP_TAC[REAL_EXP_MONO_LE; SQRT_MUL; LOG_POW] THEN
    SUBGOAL_THEN `log(&2) * &1 <= log(&2) * sqrt(&b)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; LOG_POS];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (pbeal_x4b_vec (k:A ring) w n b) U)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:num#num->real`; `m':num#num->real`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL PBEAL_X4B_VEC_INJ) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[CARD_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; PBEAL_X4B_VEC_IN;
      pbeal_x4b_vec; PBEAL_X4B_VEC_NORM; PBEAL_X4_BALL_FINITE]]);;

(* ------------------------------------------------------------------------- *)
(* The interface statement, from the explicit form.                          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_X4_BALL = prove
 (`!(k:A ring).
        number_field k
        ==> ?C b0.
              !b R. b0 <= b /\ &b * sqrt(&b) <= R
                    ==> exp(&(extension_degree(subfield_generated k {},k) I) * &b *
                            (log(R / sqrt(&(extension_degree(subfield_generated k {},k) I) * &b)) +
                             log(&2 * pi * exp(&1)) / &2) -
                            &b / &2 * log(abs(real_of_int(number_field_discriminant k))) -
                            C * sqrt(&b))
                        <= &(CARD {x | (!j. j < b ==> x j IN ring_carrier(ring_of_integers k)) /\
                                      (!j. ~(j < b) ==> x j = ring_0 k) /\
                                      sum {j | j < b}
                                          (\j. sum (complex_embeddings k)
                                                   (\g. norm(g(x j)) pow 2))
                                      <= R pow 2})`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b0:num` o MATCH_MP PBEAL_X4_BALL_EXPLICIT) THEN
  ASM_SMT_TAC[]);;
