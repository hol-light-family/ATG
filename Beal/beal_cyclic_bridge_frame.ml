(* ========================================================================= *)
(* Beal's conjecture, the bridge, second half: the stable frame bound. A     *)
(* row y of a Galois number field that belongs to a family of rows forming a *)
(* tight frame in every complex embedding (beal_cyclic_bridge_framed)        *)
(* satisfies, for flags that fit it and are stable, the bound of the         *)
(* spectral inequality with the fees replaced by the penalties of the shape  *)
(* and the archimedean term by the height of y                               *)
(* (BEAL_CYCLIC_BRIDGE_STABLE_LE). The spectral inequality is applied to     *)
(* inputs whose rows are integral multiples of the frame, balanced so that   *)
(* their Gram matrices tend to the target.                                   *)
(*                                                                           *)
(*   beal_cyclic_bridge_size s sg y     the squared norm of the row y in the *)
(*                                      embedding sg                         *)
(*   beal_cyclic_bridge_ht k s y        the double logarithmic height of y   *)
(*                                      with the chosen metric               *)
(*   beal_cyclic_bridge_frame s n sg z  the left side of the frame condition *)
(*   beal_cyclic_bridge_framed k s y L  y is a row of a family that forms a  *)
(*                                      tight frame: frame = L * target      *)
(*   beal_cyclic_bridge_orbit k n v i   every conjugate of the row v i is a  *)
(*                                      row                                  *)
(*   beal_cyclic_bridge_outer sg y      the matrix conj(sg(y r)) * sg(y t)   *)
(*   beal_cyclic_bridge_gram n sg v     1 + the sum of the outer matrices of *)
(*                                      the rows v j, j < n                  *)
(*   beal_cyclic_bridge_scale L n       inv L * inv(&n pow 2)                *)
(*   beal_cyclic_bridge_rebate s y sg M half the logarithm of the norm of    *)
(*                                      the determinant of M minus the       *)
(*                                      logarithm of the size of y           *)
(*   beal_cyclic_bridge_charge bi fl c  beal_spectral_flag_psi fl bi -       *)
(*                                      beal_spectral_flag_w fl * c          *)
(*                                                                           *)
(*   BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED integral multiples of the rows whose *)
(*                                      sizes divided by n^2 tend to 1       *)
(*   BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM    their scaled Gram matrices tend to   *)
(*                                      the target                           *)
(*   BEAL_CYCLIC_BRIDGE_INPUT_LE        the bound of an input, with the      *)
(*                                      archimedean term split into the      *)
(*                                      height of the row and the rebates    *)
(*   BEAL_CYCLIC_BRIDGE_PADDED_LE       the spectral inequality for the      *)
(*                                      input with the rows u j, j < n, and  *)
(*                                      the row x = u i                      *)
(*   BEAL_CYCLIC_BRIDGE_STABLE_LE       the stable frame bound               *)
(*                                                                           *)
(* Encoding (as in Beal/beal_spectral.ml and                                 *)
(* Beal/beal_cyclic_bridge_metric.ml).                                       *)
(* - The number field is k:complex ring with beal_spectral_field k; that it  *)
(*   is Galois over Q is galois_extension (subfield_generated k {},k) I;     *)
(*   that it is totally complex is real_embeddings k = {}; its Galois group  *)
(*   is group_carrier(galois_group (subfield_generated k {},k) I). A complex *)
(*   embedding is sg with ring_homomorphism (k,complex_ring) sg; the mean    *)
(*   over the embeddings is the sum over complex_embeddings k divided by its *)
(*   cardinality.                                                            *)
(* - A row y is a pair of complex numbers with entries in k; its multiple    *)
(*   by a is (a * FST y,a * SND y); an integral row has its entries in       *)
(*   ring_carrier(ring_of_integers k).                                       *)
(* - A family of rows is z:num->complex#complex on the indices j < n, as     *)
(*   the rows of an input of the spectral inequality                         *)
(*   (Beal/beal_spectral.ml): the family of beal_cyclic_bridge_framed is     *)
(*   then the list of rows of the inputs that the proof of                   *)
(*   BEAL_CYCLIC_BRIDGE_STABLE_LE builds, with m = n. That there is such a   *)
(*   family is an existential over n and z.                                  *)
(* - The embedding at a place is data: emb with                              *)
(*   beal_spectral_place_emb k emb, a hypothesis of every statement that     *)
(*   speaks of beal_spectral_flag_fits. A family of flags is                 *)
(*   flag:(complex->bool)->beal_flag; that almost all of them are null is    *)
(*   FINITE of the set of the places where the flag is not null.             *)
(* - The weighted sum over the finite places is beal_weighted_wsum k         *)
(*   (Beal/beal_weighted.ml); beal_weighted_total k f a says that it has the *)
(*   value a and that f has finite support. Sequences: (.. ---> a)           *)
(*   sequentially for real limits, beal_cyclic_bridge_mtendsto for matrices; *)
(*   eventually is ?n0. !n. n0 <= n ==> ...                                  *)
(* - The spectral inequality is the theorem BEAL_SPECTRAL_INEQUALITY         *)
(*   (Beal/beal_spectral_bound_inequality.ml), cited in the proof of         *)
(*   BEAL_CYCLIC_BRIDGE_PADDED_LE.                                           *)
(* - beal_cyclic_bridge_ht and beal_cyclic_bridge_rebate: the logarithms of  *)
(*   beal_cyclic_bridge_size s sg y (0 at the zero row) and of the norm of a *)
(*   determinant are lib_rlog. In BEAL_CYCLIC_BRIDGE_STABLE_LE log L has     *)
(*   0 < L from beal_cyclic_bridge_framed.                                   *)
(* - beal_cyclic_bridge_framed: the four entries (r,t) of the frame          *)
(*   condition are one equation of matrices,                                 *)
(*   beal_cyclic_bridge_frame s n sg z =                                     *)
(*   beal_cyclic_bridge_msmul (Cx L) (beal_cyclic_shape_target s). The       *)
(*   typing of the rows (entries in k) is a conjunct, and                    *)
(*   BEAL_CYCLIC_BRIDGE_FRAMED_IN is the typing of a framed row. The         *)
(*   quantifier over sg is over all ring homomorphisms (k,complex_ring),     *)
(*   which is the same as over complex_embeddings k (only values on k        *)
(*   occur).                                                                 *)
(* - BEAL_CYCLIC_BRIDGE_TENDSTO_MEAN is stated for a finite nonempty set of  *)
(*   maps complex->complex; it is used for the complex embeddings.           *)
(* - BEAL_CYCLIC_BRIDGE_TENDSTO_REBATE has no typing hypothesis (it is a     *)
(*   statement about real sequences).                                        *)
(* - BEAL_CYCLIC_BRIDGE_GRAM_XI: the matrix beal_spectral_input_xi of the    *)
(*   input with rows v is the Gram matrix.                                   *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_bridge_metric.ml,                                *)
(* Beal/beal_cyclic_bridge_interpolate.ml, Beal/beal_weighted.ml,            *)
(* Beal/beal_spectral_basic.ml, Beal/beal_spectral_bound_inequality.ml (the  *)
(* spectral inequality).                                                     *)
(* Lemmas on the rows of the cover under a homomorphism of k, used in        *)
(* Beal/beal_cyclic_bridge_bounds.ml and                                     *)
(* Beal/beal_cyclic_bridge_cyclic_frame.ml:                                  *)
(* BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN, _ROOT_MAP, _MAP_ROW.                    *)
(* The proofs.                                                               *)
(* - BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED: BEAL_CYCLIC_EXISTS_BALANCING is     *)
(*   used at the index sets {j | j < n} and {l | l < 2} with u j 0 = 1,      *)
(*   u j 1 = t j; the rows are v m j = (hh m (t j),hh m (t j) * t j).        *)
(* - BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM: the four entries of the matrix are     *)
(*   four instances of one lemma on sequences,                               *)
(*   BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM (and _FRAME_ENTRY_LIM_0 for the      *)
(*   entries off the diagonal), the limit of one entry of the scaled Gram    *)
(*   matrices; the entries of BEAL_CYCLIC_BRIDGE_OUTER_EQ are read off by    *)
(*   rewriting.                                                              *)
(* - BEAL_CYCLIC_BRIDGE_STABLE_LE: eventually is EVENTUALLY_SEQUENTIALLY,    *)
(*   the comparison of the limits REALLIM_LE; the limits of the means over   *)
(*   the embeddings are instances of BEAL_CYCLIC_BRIDGE_TENDSTO_MEAN at      *)
(*   complex_embeddings k (finite, nonempty, its elements ring               *)
(*   homomorphisms).                                                         *)
(* Priority: num (every binder is annotated).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_bridge_metric.ml";;
needs "Beal/beal_weighted.ml";;
needs "Beal/beal_cyclic_bridge_interpolate.ml";;
needs "Beal/beal_spectral_bound_inequality.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The size: the squared norm of the row in the embedding sg *)
let beal_cyclic_bridge_size = new_definition
 `beal_cyclic_bridge_size (s:beal_cyclic_shape) (sg:complex->complex)
                          (y:complex#complex) =
        beal_cyclic_shape_q s (sg(FST y),sg(SND y))`;;

let BEAL_CYCLIC_BRIDGE_SIZE_POS = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex)
    (y:complex#complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        ~(y = (Cx(&0),Cx(&0)))
        ==> &0 < beal_cyclic_bridge_size s sg y`,
  ASM_SMT_TAC[beal_cyclic_bridge_size; BEAL_CYCLIC_SHAPE_Q_POS;
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES]);;

let BEAL_CYCLIC_BRIDGE_SIZE_SMUL = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (a:complex)
    (y:complex#complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        a IN ring_carrier k /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k
        ==> beal_cyclic_bridge_size s sg (a * FST y,a * SND y) =
            norm(sg a) pow 2 * beal_cyclic_bridge_size s sg y`,
  ASM_SMT_TAC[beal_cyclic_bridge_size; BEAL_SPECTRAL_FIELD_HOM_CLAUSES;
    BEAL_CYCLIC_SHAPE_Q_SMUL]);;

(* The row of the cover has its entries in k                                 *)
let BEAL_CYCLIC_BRIDGE_BOUNDS_ROW_IN = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (w:complex) (z:complex).
        beal_spectral_field k /\ w IN ring_carrier k /\ z IN ring_carrier k
        ==> FST(beal_cyclic_shape_row s w z) IN ring_carrier k /\
            SND(beal_cyclic_shape_row s w z) IN ring_carrier k`,
  ASM_SMT_TAC[beal_cyclic_shape_row; BEAL_SPECTRAL_FIELD_CLOSED]);;

(* BEAL_CYCLIC_SHAPE_ROOT_MAP for a homomorphism of k (the statement of      *)
(* Beal/beal_cyclic_shape.ml is for homomorphisms of the algebraic numbers); *)
(* such a homomorphism maps the row of the cover at w, z to the row at its   *)
(* values                                                                    *)
let BEAL_CYCLIC_BRIDGE_BOUNDS_ROOT_MAP = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ beal_cyclic_shape_root s w
        ==> beal_cyclic_shape_root s (sg w)`,
  ASM_SMT_TAC[beal_cyclic_shape_root; BEAL_SPECTRAL_FIELD_HOM_CLAUSES;
    BEAL_SPECTRAL_FIELD_CLOSED]);;

let BEAL_CYCLIC_BRIDGE_BOUNDS_MAP_ROW = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (w:complex)
    (z:complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        w IN ring_carrier k /\ z IN ring_carrier k
        ==> (sg(FST(beal_cyclic_shape_row s w z)),
             sg(SND(beal_cyclic_shape_row s w z))) =
            beal_cyclic_shape_row s (sg w) (sg z)`,
  ASM_SMT_TAC[beal_cyclic_shape_row; BEAL_SPECTRAL_FIELD_HOM_CLAUSES;
    BEAL_SPECTRAL_FIELD_CLOSED]);;

(* The height: the double logarithmic height with the chosen metric *)
let beal_cyclic_bridge_ht = new_definition
 `beal_cyclic_bridge_ht (k:complex ring) (s:beal_cyclic_shape)
                        (y:complex#complex) =
        sum (complex_embeddings k)
            (\sg. lib_rlog(beal_cyclic_bridge_size s sg y)) /
        &(CARD(complex_embeddings k)) -
        &2 * beal_weighted_wsum k (\v. beal_spectral_delta k v y)`;;

let BEAL_CYCLIC_BRIDGE_HT_SMUL = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (a:complex) (y:complex#complex).
        beal_spectral_field k /\
        a IN ring_carrier k /\ ~(a = Cx(&0)) /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        ~(y = (Cx(&0),Cx(&0)))
        ==> beal_cyclic_bridge_ht k s (a * FST y,a * SND y) =
            beal_cyclic_bridge_ht k s y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  REWRITE_TAC[beal_cyclic_bridge_ht] THEN
  (* log(size (a y)) = 2 log(norm(sg a)) + log(size y) *)
  SUBGOAL_THEN
   `sum (complex_embeddings k)
        (\sg. lib_rlog(beal_cyclic_bridge_size s sg (a * FST y,a * SND y))) =
    &2 * sum (complex_embeddings k) (\sg. lib_rlog(norm(sg a))) +
    sum (complex_embeddings k)
        (\sg. lib_rlog(beal_cyclic_bridge_size s sg (y:complex#complex)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `sg:complex->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_SIZE_SMUL] THEN
    ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_SIZE_POS; BEAL_SPECTRAL_FIELD_HOM_CLAUSES;
      COMPLEX_NORM_ZERO; LIB_RLOG_MUL; REAL_POW_EQ_0; LIB_RLOG_POW];
    ALL_TAC] THEN
  (* the place sum of delta (a y), by the product formula *)
  SUBGOAL_THEN
   `beal_weighted_wsum k
      (\v. beal_spectral_delta k v (a * FST y,a * SND y)) =
    sum (complex_embeddings k) (\sg. lib_rlog(norm(sg a))) /
    &(CARD(complex_embeddings k)) +
    beal_weighted_wsum k (\v. beal_spectral_delta k v y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_EQ THEN
    MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_CONGR THEN
    EXISTS_TAC
     `\v:complex->bool.
         --(lib_rlog(tr_arith_fin_place_abv k v a)) +
         beal_spectral_delta k v y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_WEIGHTED_TOTAL_ADD THEN
     ASM_SMT_TAC[BEAL_WEIGHTED_TOTAL_LOG; BEAL_WEIGHTED_TOTAL_NEG;
       BEAL_WEIGHTED_TOTAL_WSUM; BEAL_SPECTRAL_EVENTUALLY_DELTA];
      ASM_SMT_TAC[BEAL_SPECTRAL_DELTA_SMUL; LIB_RLOG_POS;
        BEAL_SPECTRAL_ABV_CLAUSES]];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* The sum over the rows z j, j < n, of the matrices                         *)
(* conj(sg(z j r)) * sg(z j t) / size s sg (z j) (the left side of the frame *)
(* condition of beal_cyclic_bridge_framed and of                             *)
(* BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM)                                          *)
let beal_cyclic_bridge_frame = new_definition
 `beal_cyclic_bridge_frame (s:beal_cyclic_shape) (n:num)
                           (sg:complex->complex) (z:num->complex#complex) =
        ((vsum {j:num | j < n}
               (\j. cnj(sg(FST(z j))) * sg(FST(z j)) /
                    Cx(beal_cyclic_bridge_size s sg (z j))),
          vsum {j:num | j < n}
               (\j. cnj(sg(FST(z j))) * sg(SND(z j)) /
                    Cx(beal_cyclic_bridge_size s sg (z j)))),
         (vsum {j:num | j < n}
               (\j. cnj(sg(SND(z j))) * sg(FST(z j)) /
                    Cx(beal_cyclic_bridge_size s sg (z j))),
          vsum {j:num | j < n}
               (\j. cnj(sg(SND(z j))) * sg(SND(z j)) /
                    Cx(beal_cyclic_bridge_size s sg (z j)))))`;;

(* A framed row: a row included, together with all conjugates up to scale,   *)
(* in a family of rows forming a tight frame in each complex embedding       *)
let beal_cyclic_bridge_framed = new_definition
 `beal_cyclic_bridge_framed (k:complex ring) (s:beal_cyclic_shape)
                            (y:complex#complex) (L:real) <=>
        &0 < L /\
        ?(n:num) (z:num->complex#complex).
            (!i. i < n
                 ==> FST(z i) IN ring_carrier k /\
                     SND(z i) IN ring_carrier k) /\
            (?i. i < n /\ y = z i) /\
            (!i. i < n ==> ~(FST(z i) = Cx(&0))) /\
            (!ta. ta IN group_carrier
                         (galois_group (subfield_generated k {},k) I)
                  ==> ?i. i < n /\
                          ta(SND y / FST y) = SND(z i) / FST(z i)) /\
            (!sg. ring_homomorphism (k,complex_ring) sg
                  ==> beal_cyclic_bridge_frame s n sg z =
                      beal_cyclic_bridge_msmul (Cx L)
                        (beal_cyclic_shape_target s))`;;

(* The typing of a framed row *)
let BEAL_CYCLIC_BRIDGE_FRAMED_IN = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (y:complex#complex) (L:real).
        beal_cyclic_bridge_framed k s y L
        ==> FST y IN ring_carrier k /\ SND y IN ring_carrier k /\ &0 < L`,
  ASM_SMT_TAC[beal_cyclic_bridge_framed]);;

let BEAL_CYCLIC_BRIDGE_FRAMED_NE_ZERO = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (y:complex#complex) (L:real).
        beal_cyclic_bridge_framed k s y L ==> ~(y = (Cx(&0),Cx(&0)))`,
  ASM_SMT_TAC[beal_cyclic_bridge_framed]);;

(* The orbit condition: every conjugate of the row i is a row *)
let beal_cyclic_bridge_orbit = new_definition
 `beal_cyclic_bridge_orbit (k:complex ring) (n:num)
                           (v:num->complex#complex) (i:num) <=>
        !ta. ta IN group_carrier(galois_group (subfield_generated k {},k) I)
             ==> ?j. j < n /\ v j = (ta(FST(v i)),ta(SND(v i)))`;;

(* Integral multiples of the rows, closed under the group at the row i,      *)
(* whose sizes divided by n^2 tend to 1                                      *)
let BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (n:num) (z:num->complex#complex)
    (i:num).
        beal_spectral_field k /\
        (!j. j < n
             ==> FST(z j) IN ring_carrier k /\ SND(z j) IN ring_carrier k /\
                 ~(FST(z j) = Cx(&0))) /\
        i < n /\
        (!ta. ta IN group_carrier(galois_group (subfield_generated k {},k) I)
              ==> ?j. j < n /\
                      ta(SND(z i) / FST(z i)) = SND(z j) / FST(z j))
        ==> ?v:num->num->complex#complex.
                (!m j. j < n
                       ==> FST(v m j) IN ring_carrier(ring_of_integers k) /\
                           SND(v m j) IN ring_carrier(ring_of_integers k)) /\
                (!m. beal_cyclic_bridge_orbit k n (v m) i) /\
                (!m j. j < n
                       ==> ?a. a IN ring_carrier k /\
                               v m j = (a * FST(z j),a * SND(z j))) /\
                (!j sg. j < n /\ ring_homomorphism (k,complex_ring) sg
                        ==> ((\m. beal_cyclic_bridge_size s sg (v m j) /
                                  &m pow 2) ---> &1) sequentially)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FIELD_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> SND((z:num->complex#complex) j) / FST(z j) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* with t j = z j 1 / z j 0, u j = (1, t j), h x = 1 / sqrt(Q (1, x)) *)
  MP_TAC(SPECL
   [`k:complex ring`; `{j:num | j < n}`; `{l:num | l < 2}`;
    `\j:num. SND((z:num->complex#complex) j) / FST(z j)`;
    `\(j:num) (l:num). if l = 0 then Cx(&1)
                       else SND((z:num->complex#complex) j) / FST(z j)`;
    `\x:complex. inv(sqrt(beal_cyclic_shape_q s (Cx(&1),x)))`]
   BEAL_CYCLIC_EXISTS_BALANCING) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CYCLIC_SHAPE_Q_CONJ; CNJ_CX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:num->complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\(m:num) (j:num).
       ((hh:num->complex->complex) m
          (SND((z:num->complex#complex) j) / FST(z j)),
        hh m (SND(z j) / FST(z j)) * (SND(z j) / FST(z j)))` THEN
  REWRITE_TAC[beal_cyclic_bridge_orbit] THEN REPEAT CONJ_TAC THENL
   [(* the rows are integral *)
    REPEAT STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `j:num`; `0`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; REWRITE_TAC[COMPLEX_MUL_RID]];
      FIRST_ASSUM(MP_TAC o SPECL [`m:num`; `j:num`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; REWRITE_TAC[ARITH]]];
    (* the orbit of the row i *)
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      ASSUME_TAC th THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MP_TAC(SPEC_ALL BEAL_SPECTRAL_GAL_HOM) THEN
    ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_HOM_CLAUSES];
    (* the rows are multiples of the z j *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC
     `(hh:num->complex->complex) m
        (SND((z:num->complex#complex) j) / FST(z j)) / FST(z j)` THEN
    ASM_SIMP_TAC[PAIR_EQ] THEN
    SUBGOAL_THEN `~(FST((z:num->complex#complex) j) = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[]; CONV_TAC COMPLEX_FIELD];
    (* the sizes: norm(sg(hh m (t j)) / m)^2 * B tends to B / B *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `B = beal_cyclic_shape_q s
            (Cx(&1),
             (sg:complex->complex)
               (SND((z:num->complex#complex) j) / FST(z j)))` THEN
    SUBGOAL_THEN
     `!m. beal_cyclic_bridge_size s sg
            ((hh:num->complex->complex) m
               (SND((z:num->complex#complex) j) / FST(z j)),
             hh m (SND(z j) / FST(z j)) * SND(z j) / FST(z j)) / &m pow 2 =
          norm(inv(Cx(&m)) * sg(hh m (SND(z j) / FST(z j)))) pow 2 * B`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `m:num` THEN
      MP_TAC(SPECL
       [`k:complex ring`; `s:beal_cyclic_shape`; `sg:complex->complex`;
        `(hh:num->complex->complex) m
           (SND((z:num->complex#complex) j) / FST(z j))`;
        `(Cx(&1),SND((z:num->complex#complex) j) / FST(z j))`]
       BEAL_CYCLIC_BRIDGE_SIZE_SMUL) THEN
      ASM_SMT_TAC[COMPLEX_MUL_RID; beal_cyclic_bridge_size;
        BEAL_SPECTRAL_FIELD_HOM_CLAUSES; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
        COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POW_MUL; REAL_POW_INV; real_div];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 = norm(Cx(inv(sqrt B))) pow 2 * B` SUBST1_TAC THENL
     [ASM_SMT_TAC[COMPLEX_NORM_CX; REAL_POW2_ABS; REAL_POW_INV; SQRT_POW_2;
       REAL_MUL_LINV; BEAL_CYCLIC_SHAPE_Q_POS];
      ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_RMUL THEN MATCH_MP_TAC REALLIM_POW THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `sg:complex->complex`]) THEN
    ASM_SIMP_TAC[LIM_NORM; TENDSTO_REAL;
      o_DEF]]);;

(* The outer matrix of a row: the entry (r,t) is conj(sg(y r)) * sg(y t) *)
let beal_cyclic_bridge_outer = new_definition
 `beal_cyclic_bridge_outer (sg:complex->complex) (y:complex#complex) =
        ((cnj(sg(FST y)) * sg(FST y),cnj(sg(FST y)) * sg(SND y)),
         (cnj(sg(SND y)) * sg(FST y),cnj(sg(SND y)) * sg(SND y)))`;;

let BEAL_CYCLIC_BRIDGE_OUTER_EQ = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex)
    (y:complex#complex) (z:complex#complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        FST y IN ring_carrier k /\ SND y IN ring_carrier k /\
        ~(y = (Cx(&0),Cx(&0))) /\
        (?a. a IN ring_carrier k /\ z = (a * FST y,a * SND y))
        ==> beal_cyclic_bridge_outer sg z =
            beal_cyclic_bridge_msmul
              (Cx(beal_cyclic_bridge_size s sg z) /
               Cx(beal_cyclic_bridge_size s sg y))
              (beal_cyclic_bridge_outer sg y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_SIZE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_SIZE_SMUL] THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cyclic_bridge_outer; beal_cyclic_bridge_msmul;
               CX_MUL; CX_POW; CNJ_MUL; PAIR_EQ; COMPLEX_NORM_POW_2] THEN
  SUBGOAL_THEN `~(Cx(beal_cyclic_bridge_size s sg y) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD]);;

(* The Gram matrix: 1 + the sum of the outer matrices of the rows *)
let beal_cyclic_bridge_gram = new_definition
 `beal_cyclic_bridge_gram (n:num) (sg:complex->complex)
                          (v:num->complex#complex) =
        ((Cx(&1) +
          vsum {j:num | j < n} (\j. cnj(sg(FST(v j))) * sg(FST(v j))),
          vsum {j:num | j < n} (\j. cnj(sg(FST(v j))) * sg(SND(v j)))),
         (vsum {j:num | j < n} (\j. cnj(sg(SND(v j))) * sg(FST(v j))),
          Cx(&1) +
          vsum {j:num | j < n} (\j. cnj(sg(SND(v j))) * sg(SND(v j)))))`;;

(* The matrix beal_spectral_input_xi of an input with the rows v is their    *)
(* Gram matrix                                                               *)
let BEAL_CYCLIC_BRIDGE_GRAM_XI = prove
 (`!(bi:beal_band) (x:complex#complex) (flag:(complex->bool)->beal_flag)
    (n:num) (v:num->complex#complex) (slot:(complex->complex)->num)
    (sg:complex->complex).
        beal_spectral_input_xi (bi,x,flag,n,v,slot) sg =
        beal_cyclic_bridge_gram n sg v`,
  REWRITE_TAC[beal_spectral_input_xi; beal_spectral_input_m;
              beal_spectral_input_l; beal_cyclic_bridge_gram]);;

let beal_cyclic_bridge_scale = new_definition
 `beal_cyclic_bridge_scale (L:real) (n:num) = inv L * inv(&n pow 2)`;;

(* Two lemmas of analysis for BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM: the limit of  *)
(* one entry of the scaled Gram matrices, from the limits of the sizes and   *)
(* the frame sum                                                             *)
let BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM = prove
 (`!(n:num) (c:num->num->real) (e:num->num->complex) (w:num->complex)
    (d:complex) (L:real) (tt:complex).
        &0 < L /\
        (!j. j < n ==> ((\m. c m j / &m pow 2) ---> &1) sequentially) /\
        (!m j. j < n ==> e m j = Cx(c m j) * w j) /\
        vsum {j:num | j < n} w = Cx L * tt
        ==> ((\m. Cx(inv L * inv(&m pow 2)) *
                  (d + vsum {j:num | j < n} (\j. e m j))) --> tt)
            sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:num. Cx(inv L * inv(&m pow 2)) *
             (d + vsum {j:num | j < n} (\j. e m j))) =
    (\m. Cx(inv L) *
         (Cx(inv(&m pow 2)) * d +
          vsum {j:num | j < n} (\j. Cx(c m j / &m pow 2) * w j)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[real_div; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tt = Cx(inv L) *
         (Cx(&0) * d + vsum {j:num | j < n} (\j. Cx(&1) * w j))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
      ETA_AX; CX_INV] THEN
    SUBGOAL_THEN `~(Cx L = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
    MP_TAC(SPEC `2` REALLIM_1_OVER_POW) THEN REWRITE_TAC[ARITH;
      REALLIM_COMPLEX; o_DEF];
    MATCH_MP_TAC LIM_VSUM THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
    ASM_SMT_TAC[REALLIM_COMPLEX; o_DEF]]);;

let BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM_0 = prove
 (`!(n:num) (c:num->num->real) (e:num->num->complex) (w:num->complex)
    (L:real) (tt:complex).
        &0 < L /\
        (!j. j < n ==> ((\m. c m j / &m pow 2) ---> &1) sequentially) /\
        (!m j. j < n ==> e m j = Cx(c m j) * w j) /\
        vsum {j:num | j < n} w = Cx L * tt
        ==> ((\m. Cx(inv L * inv(&m pow 2)) *
                  vsum {j:num | j < n} (\j. e m j)) --> tt)
            sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `c:num->num->real`; `e:num->num->complex`;
                `w:num->complex`; `Cx(&0)`; `L:real`; `tt:complex`]
    BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID]);;

let BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (sg:complex->complex) (L:real)
    (n:num) (z:num->complex#complex) (v:num->num->complex#complex).
        beal_spectral_field k /\ ring_homomorphism (k,complex_ring) sg /\
        &0 < L /\
        (!j. j < n
             ==> FST(z j) IN ring_carrier k /\ SND(z j) IN ring_carrier k /\
                 ~(z j = (Cx(&0),Cx(&0)))) /\
        beal_cyclic_bridge_frame s n sg z =
        beal_cyclic_bridge_msmul (Cx L) (beal_cyclic_shape_target s) /\
        (!m j. j < n
               ==> ?a. a IN ring_carrier k /\
                       v m j = (a * FST(z j),a * SND(z j))) /\
        (!j. j < n
             ==> ((\m. beal_cyclic_bridge_size s sg (v m j) / &m pow 2)
                  ---> &1) sequentially)
        ==> beal_cyclic_bridge_mtendsto
              (\m. beal_cyclic_bridge_msmul
                     (Cx(beal_cyclic_bridge_scale L m))
                     (beal_cyclic_bridge_gram n sg (v m)))
              (beal_cyclic_shape_target s)`,
  let tac th =
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`] th)) THEN
    EXISTS_TAC `\(m:num) (j:num).
       beal_cyclic_bridge_size s sg ((v:num->num->complex#complex) m j)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cyclic_bridge_frame; beal_cyclic_bridge_msmul; PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!(m:num) (j:num).
        j < n
        ==> beal_cyclic_bridge_outer sg ((v:num->num->complex#complex) m j) =
            beal_cyclic_bridge_msmul
              (Cx(beal_cyclic_bridge_size s sg (v m j)) /
               Cx(beal_cyclic_bridge_size s sg ((z:num->complex#complex) j)))
              (beal_cyclic_bridge_outer sg (z j))`
  MP_TAC THENL
   [ASM_MESON_TAC[BEAL_CYCLIC_BRIDGE_OUTER_EQ]; ALL_TAC] THEN
  REWRITE_TAC[beal_cyclic_bridge_outer; beal_cyclic_bridge_msmul; PAIR_EQ;
    beal_cyclic_bridge_mtendsto; beal_cyclic_bridge_gram;
    beal_cyclic_bridge_scale] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THEN
  (tac BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM ORELSE
   tac BEAL_CYCLIC_BRIDGE_FRAME_ENTRY_LIM_0));;

let beal_cyclic_bridge_rebate = new_definition
 `beal_cyclic_bridge_rebate (s:beal_cyclic_shape) (y:complex#complex)
        (sg:complex->complex) (M:(complex#complex)#(complex#complex)) =
        lib_rlog(norm(beal_spectral_det2 M)) / &2 -
        lib_rlog(beal_cyclic_bridge_size s sg y)`;;

let beal_cyclic_bridge_charge = new_definition
 `beal_cyclic_bridge_charge (bi:beal_band) (fl:beal_flag) (c:real) =
        beal_spectral_flag_psi fl bi - beal_spectral_flag_w fl * c`;;

let BEAL_CYCLIC_BRIDGE_CHARGE_NULL = prove
 (`!(fl:beal_flag) (bi:beal_band) (c:real).
        beal_spectral_flag_null fl
        ==> beal_cyclic_bridge_charge bi fl c = &0`,
  ASM_SMT_TAC[beal_cyclic_bridge_charge; BEAL_SPECTRAL_FLAG_NULL_PSI_EQ_ZERO;
    beal_spectral_flag_null]);;

(* The bound of an input, with the archimedean term split into the height    *)
(* of the row and the rebates                                                *)
let BEAL_CYCLIC_BRIDGE_INPUT_LE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (inp:beal_input).
        beal_spectral_field k /\ beal_spectral_input k emb inp /\
        beal_spectral_input_bound k inp
        ==> beal_weighted_wsum k
              (\v. beal_cyclic_bridge_charge (beal_spectral_input_band inp)
                     (beal_spectral_input_flag inp v)
                     (beal_spectral_input_s k inp v)) <=
            beal_band_width (beal_spectral_input_band inp) *
            (beal_cyclic_bridge_ht k s (beal_spectral_input_x inp) +
             sum (complex_embeddings k)
                 (\sg. beal_cyclic_bridge_rebate s (beal_spectral_input_x inp)
                         sg (beal_spectral_input_xi inp sg)) /
             &(CARD(complex_embeddings k)) +
             &2 * beal_band_len (beal_spectral_input_band inp) +
             &4 * beal_spectral_theta (beal_spectral_input_band inp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the total of the charges (BEAL_SPECTRAL_INPUT_FINITE_PSI, _FINITE_W) *)
  MP_TAC(ISPECL
   [`k:complex ring`;
    `\v:complex->bool.
        beal_cyclic_bridge_charge (beal_spectral_input_band inp)
          (beal_spectral_input_flag inp v) (beal_spectral_input_s k inp v)`]
   BEAL_WEIGHTED_TOTAL_WSUM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_UNION; BEAL_SPECTRAL_INPUT_FINITE_PSI;
      BEAL_SPECTRAL_INPUT_FINITE_W; beal_cyclic_bridge_charge];
    DISCH_TAC] THEN
  (* the total of delta, times 2 width, added *)
  MP_TAC(ISPECL
   [`k:complex ring`;
    `\v:complex->bool. beal_spectral_delta k v (beal_spectral_input_x inp)`]
   BEAL_WEIGHTED_TOTAL_WSUM) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                  `inp:beal_input`] BEAL_SPECTRAL_INPUT_FINITE_DELTA) THEN
    ASM_REWRITE_TAC[beal_spectral_input_delta];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `&2 * beal_band_width (beal_spectral_input_band inp)` o
    MATCH_MP (ONCE_REWRITE_RULE[RIGHT_IMP_FORALL_THM]
      (ONCE_REWRITE_RULE[SWAP_FORALL_THM] BEAL_WEIGHTED_TOTAL_MUL))) THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP BEAL_WEIGHTED_TOTAL_EQ
     (MATCH_MP BEAL_WEIGHTED_TOTAL_ADD (CONJ th th2))))) THEN
  REWRITE_TAC[] THEN
  (* the left side of beal_spectral_input_bound is that sum *)
  UNDISCH_TAC `beal_spectral_input_bound k inp` THEN
  REWRITE_TAC[beal_spectral_input_bound; beal_spectral_input_delta] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [beal_weighted_wsum] THEN
  REWRITE_TAC[beal_cyclic_bridge_charge;
    REAL_ARITH `(a - b) + (&2 * c) * d = a + &2 * c * d - b`] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  (* the right side: ht + the mean rebate is j - 2 wsum delta *)
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[beal_cyclic_bridge_ht; beal_cyclic_bridge_rebate;
              beal_spectral_input_j] THEN
  ASM_SIMP_TAC[SUM_SUB; FINITE_COMPLEX_EMBEDDINGS;
    BEAL_SPECTRAL_FIELD_NUMBER_FIELD] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* The spectral inequality for the input whose rows are u j, j < n, and      *)
(* whose row x is u i. From BEAL_CYCLIC_BRIDGE_INPUT_LE: the construction of *)
(* the input from rows closed under the group.                               *)
let BEAL_CYCLIC_BRIDGE_PADDED_LE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (bi:beal_band)
    (flag:(complex->bool)->beal_flag) (n:num) (u:num->complex#complex)
    (i:num).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        beal_spectral_place_emb k emb /\
        (!j. j < n
             ==> FST(u j) IN ring_carrier(ring_of_integers k) /\
                 SND(u j) IN ring_carrier(ring_of_integers k)) /\
        i < n /\
        beal_spectral_stable k bi flag /\
        FINITE {v | v IN tr_arith_fin_place k /\
                    ~beal_spectral_flag_null (flag v)} /\
        beal_cyclic_bridge_orbit k n u i /\
        ~(u i = (Cx(&0),Cx(&0))) /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_spectral_flag_fits k emb (flag v) v (u i))
        ==> beal_weighted_wsum k
              (\v. beal_cyclic_bridge_charge bi (flag v)
                     (sum (complex_embeddings k)
                          (\sg. beal_spectral_flag_fee (flag v)
                                  (beal_cyclic_bridge_gram n sg u)) /
                      &(CARD(complex_embeddings k)))) <=
            beal_band_width bi *
            (beal_cyclic_bridge_ht k s (u i) +
             sum (complex_embeddings k)
                 (\sg. beal_cyclic_bridge_rebate s (u i) sg
                         (beal_cyclic_bridge_gram n sg u)) /
             &(CARD(complex_embeddings k)) +
             &2 * beal_band_len bi + &4 * beal_spectral_theta bi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cyclic_bridge_orbit]) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `slot:(complex->complex)->num`) THEN
  SUBGOAL_THEN
   `beal_spectral_input k emb
      ((bi:beal_band),(u:num->complex#complex) i,
       (flag:(complex->bool)->beal_flag),(n:num),u,
       (slot:(complex->complex)->num))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_spectral_input; beal_spectral_input_band;
                 beal_spectral_input_x; beal_spectral_input_flag;
                 beal_spectral_input_m; beal_spectral_input_l;
                 beal_spectral_input_slot];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:complex ring`; `emb:(complex->bool)->complex->real`;
    `s:beal_cyclic_shape`;
    `((bi:beal_band),(u:num->complex#complex) i,
      (flag:(complex->bool)->beal_flag),(n:num),u,
      (slot:(complex->complex)->num))`]
   BEAL_CYCLIC_BRIDGE_INPUT_LE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_spectral_inequality; BEAL_SPECTRAL_INEQUALITY];
    REWRITE_TAC[beal_spectral_input_s; BEAL_CYCLIC_BRIDGE_GRAM_XI;
      beal_spectral_input_band; beal_spectral_input_x;
      beal_spectral_input_flag]]);;

let BEAL_CYCLIC_BRIDGE_TENDSTO_REBATE = prove
 (`!(s:beal_cyclic_shape) (L:real) (sg:complex->complex)
    (y:num->complex#complex) (M:num->(complex#complex)#(complex#complex)).
        &0 < L /\
        ((\n. lib_rlog(norm(beal_spectral_det2(M n))) / &2 +
              log(beal_cyclic_bridge_scale L n)) ---> &0) sequentially /\
        ((\n. beal_cyclic_bridge_size s sg (y n) / &n pow 2) ---> &1)
        sequentially
        ==> ((\n. beal_cyclic_bridge_rebate s (y n) sg (M n)) ---> log L)
            sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n:num. (lib_rlog(norm(beal_spectral_det2
               ((M:num->(complex#complex)#(complex#complex)) n))) / &2 +
             log(beal_cyclic_bridge_scale L n)) -
            log(beal_cyclic_bridge_size s sg ((y:num->complex#complex) n) /
                &n pow 2) + log L` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `((\n. beal_cyclic_bridge_size s sg ((y:num->complex#complex) n) /
            &n pow 2) ---> &1) sequentially` THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN EXISTS_TAC `n0 + 1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_SMT_TAC[REAL_POW_LT; REAL_LT_RDIV_EQ; beal_cyclic_bridge_rebate;
      beal_cyclic_bridge_scale; LIB_RLOG_POS; LOG_DIV; LOG_MUL; LOG_INV;
      REAL_LT_INV_EQ];
    GEN_REWRITE_TAC LAND_CONV
     [REAL_ARITH `x = (&0 - &0) + x`] THEN
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_SUB THEN ASM_SMT_TAC[REALLIM_REAL_CONTINUOUS_FUNCTION;
      REAL_CONTINUOUS_AT_LOG; LOG_1]]);;

(* The limit of the means, for a finite nonempty set of maps *)
let BEAL_CYCLIC_BRIDGE_TENDSTO_MEAN = prove
 (`!(t:(complex->complex)->bool) (h:num->(complex->complex)->real) (a:real).
        FINITE t /\ ~(t = {}) /\
        (!sg. sg IN t ==> ((\n. h n sg) ---> a) sequentially)
        ==> ((\n. sum t (\sg. h n sg) / &(CARD t)) ---> a) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a = sum t (\sg:complex->complex. (a:real)) / &(CARD t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_CONST] THEN
    SUBGOAL_THEN `~(&(CARD(t:(complex->complex)->bool)) = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[real_div; REALLIM_RMUL; REALLIM_SUM]);;

let BEAL_CYCLIC_BRIDGE_EVENTUALLY_NE = prove
 (`!(k:complex ring) (s:beal_cyclic_shape) (y:num->complex#complex).
        beal_spectral_field k /\
        (!sg. sg IN complex_embeddings k
              ==> ((\n. beal_cyclic_bridge_size s sg (y n) / &n pow 2)
                   ---> &1) sequentially)
        ==> ?n0:num. !n. n0 <= n ==> ~(y n = (Cx(&0),Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SPECTRAL_FIELD_NUMBER_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg:complex->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:complex->complex`) THEN
  ASM_REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[TAUT `(a ==> ~b) <=> (b ==> ~a)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `sg:complex->complex`]
    BEAL_SPECTRAL_FIELD_HOM_CLAUSES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[beal_cyclic_bridge_size; beal_cyclic_shape_q;
                  COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_NORM_0] THEN
  REAL_ARITH_TAC);;

(* The stable frame bound *)
let BEAL_CYCLIC_BRIDGE_STABLE_LE = prove
 (`!(k:complex ring) (emb:(complex->bool)->complex->real)
    (s:beal_cyclic_shape) (bi:beal_band)
    (flag:(complex->bool)->beal_flag) (y:complex#complex) (L:real).
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        beal_spectral_place_emb k emb /\
        beal_cyclic_bridge_framed k s y L /\
        beal_spectral_stable k bi flag /\
        FINITE {v | v IN tr_arith_fin_place k /\
                    ~beal_spectral_flag_null (flag v)} /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_spectral_flag_fits k emb (flag v) v y)
        ==> beal_weighted_wsum k
              (\v. beal_spectral_flag_psi (flag v) bi -
                   beal_spectral_flag_w (flag v) *
                   beal_cyclic_shape_penalty s (flag v)) <=
            beal_band_width bi *
            (beal_cyclic_bridge_ht k s y + log L +
             &2 * beal_band_len bi + &4 * beal_spectral_theta bi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_cyclic_bridge_framed]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `z:num->complex#complex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  (* the balanced integral multiples u m j *)
  MP_TAC(SPEC_ALL BEAL_CYCLIC_BRIDGE_EXISTS_BALANCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->num->complex#complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE(complex_embeddings (k:complex ring)) /\
    ~(complex_embeddings k = {}) /\
    (!sg. sg IN complex_embeddings k
          ==> ring_homomorphism (k,complex_ring) sg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SPECTRAL_FIELD_NUMBER_FIELD; FINITE_COMPLEX_EMBEDDINGS;
      COMPLEX_EMBEDDINGS_NONEMPTY; complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the fees along the Gram matrices (BEAL_CYCLIC_SHAPE_TENDSTO_FEES) *)
  SUBGOAL_THEN
   `!sg. ring_homomorphism (k,complex_ring) sg
         ==> ((\m. lib_rlog(norm(beal_spectral_det2
                     (beal_cyclic_bridge_gram n sg
                        ((u:num->num->complex#complex) m)))) / &2 +
                   log(beal_cyclic_bridge_scale L m)) ---> &0) sequentially /\
             (!fl. ((\m. beal_spectral_flag_fee fl
                           (beal_cyclic_bridge_gram n sg (u m))) --->
                    beal_cyclic_shape_penalty s fl) sequentially)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CYCLIC_SHAPE_TENDSTO_FEES THEN CONJ_TAC THENL
     [EXISTS_TAC `1` THEN ASM_SMT_TAC[beal_cyclic_bridge_scale; REAL_LT_MUL;
       REAL_LT_INV_EQ; REAL_POW_LT];
      MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_TENDSTO_GRAM THEN
      MAP_EVERY EXISTS_TAC [`k:complex ring`; `z:num->complex#complex`] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  EXISTS_TAC `\m:num. beal_weighted_wsum k
              (\v. beal_cyclic_bridge_charge bi (flag v)
                     (sum (complex_embeddings k)
                          (\sg. beal_spectral_flag_fee (flag v)
                                  (beal_cyclic_bridge_gram n sg
                                    ((u:num->num->complex#complex) m))) /
                      &(CARD(complex_embeddings k))))` THEN
  EXISTS_TAC `\m:num. beal_band_width bi *
            (beal_cyclic_bridge_ht k s ((z:num->complex#complex) i) +
             sum (complex_embeddings k)
                 (\sg. beal_cyclic_bridge_rebate s
                         ((u:num->num->complex#complex) m i) sg
                         (beal_cyclic_bridge_gram n sg (u m))) /
             &(CARD(complex_embeddings k)) +
             &2 * beal_band_len bi + &4 * beal_spectral_theta bi)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN REPEAT CONJ_TAC THENL
   [(* the charges tend to the charges at the penalties *)
    MATCH_MP_TAC BEAL_WEIGHTED_TENDSTO_WSUM THEN CONJ_TAC THENL
     [X_GEN_TAC `v:complex->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[beal_cyclic_bridge_charge] THEN
      MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
      MATCH_MP_TAC REALLIM_LMUL THEN
      MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_TENDSTO_MEAN THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      ASM_SMT_TAC[BEAL_CYCLIC_BRIDGE_CHARGE_NULL; beal_cyclic_bridge_charge]];
    (* the mean rebate tends to log L *)
    MATCH_MP_TAC REALLIM_LMUL THEN
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_TENDSTO_MEAN THEN
    ASM_SIMP_TAC[BEAL_CYCLIC_BRIDGE_TENDSTO_REBATE];
    (* eventually the spectral inequality applies to the rows u m            *)
    (* (BEAL_CYCLIC_BRIDGE_PADDED_LE) and the height of u m i is that of y   *)
    (* (BEAL_CYCLIC_BRIDGE_HT_SMUL)                                          *)
    MP_TAC(ISPECL [`k:complex ring`; `s:beal_cyclic_shape`;
                   `\m:num. (u:num->num->complex#complex) m i`]
      BEAL_CYCLIC_BRIDGE_EVENTUALLY_NE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `n0:num` THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `m:num` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a. a IN ring_carrier k /\
          (u:num->num->complex#complex) m i = (a * FST(z i),a * SND(z i))`
    (X_CHOOSE_THEN `a:complex` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ua")))
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(a = Cx(&0))` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:complex ring`; `s:beal_cyclic_shape`; `a:complex`;
                   `(z:num->complex#complex) i`]
      BEAL_CYCLIC_BRIDGE_HT_SMUL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ua" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC BEAL_CYCLIC_BRIDGE_PADDED_LE THEN
    EXISTS_TAC `emb:(complex->bool)->complex->real` THEN
    ASM_SIMP_TAC[BEAL_SPECTRAL_FLAG_FITS_SMUL]]);;

type_invention_error := false;;
