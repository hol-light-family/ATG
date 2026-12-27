(* ========================================================================= *)
(* Consequences of decodability. At one residue characteristic the packet    *)
(* dimension is at most the ambient one; a test on packet sections at the    *)
(* target gives a left inverse of the reduced first probe; lifting and the   *)
(* disjointness of rows give left inverses over the number field of the      *)
(* first probe and of its differences with the other probes (full column     *)
(* rank).                                                                    *)
(*                                                                           *)
(*   ABC_COST_DATA_RESIDUE_CARD_B_LE     CARD B <= CARD V (residue evidence) *)
(*   ABC_COST_DATA_RESIDUE_LEFT_INV_FIRST_RED                                *)
(*                                       a left inverse of the reduced first *)
(*                                       probe                               *)
(*   ABC_COST_DATA_LEFT_INV_FIRST        a left inverse of the first probe   *)
(*   ABC_COST_DATA_LEFT_INV_DIFF         a left inverse of the first probe   *)
(*                                       minus that of another alternative   *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_data.ml, ABC/abc_probes.ml, matrices of            *)
(* Library/rmatrix.ml).                                                      *)
(* - The data are d:(A,num)abc_cost_data with                                *)
(*   abc_cost_data k sc {i | i < abc_scale_big_n sc} d; the residue          *)
(*   evidence is res with abc_cost_data_residue k sc d p res; the number     *)
(*   field is k:A ring with field k and number_field k.                      *)
(* - The probe at the label i and the alternative a is the probe of the      *)
(*   loose probe data (ABC/abc_probes.ml), with rows Row and columns Col.    *)
(*   That B is a left inverse of the reduced matrix M is                     *)
(*   rmatrix_mul (integer_mod_ring p) Col Row Col B                          *)
(*   (rmatrix_map red Row Col M) = rmatrix_1 (integer_mod_ring p) Col; over  *)
(*   the number field the product is taken with the probe itself (the        *)
(*   probes are integral elements of k), and with rmatrix_sub k Row Col for  *)
(*   the differences. The left inverses are in rmatrix.                      *)
(* - The labels are i < abc_scale_big_n sc; another alternative is l IN alt  *)
(*   with ~(l = first).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_data.ml";;
needs "ABC/abc_cost_probe_rank.ml";;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_DATA_RESIDUE_CARD_B_LE = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) p res.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res
        ==> CARD (abc_cost_data_residue_b res) <=
            CARD (abc_cost_data_residue_v res)`,
  ASM_SMT_TAC[abc_cost_data; abc_cost_data_residue; FIELD_INTEGER_MOD_RING;
    TR_MATRIX_RANK_LE_OF_FACTOR; TR_MATRIX_RANK_ONE]);;

let ABC_COST_DATA_RESIDUE_LEFT_INV_FIRST_RED = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) p res i.
        abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res /\ i < abc_scale_big_n sc
        ==> ?B. B IN rmatrix (integer_mod_ring p)
                       (abc_loose_probe_data_col
                          (abc_cost_data_to_loose_probe_data d))
                       (abc_loose_probe_data_row
                          (abc_cost_data_to_loose_probe_data d)) /\
                rmatrix_mul (integer_mod_ring p)
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_row
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  B
                  (rmatrix_map (abc_cost_data_residue_red res)
                     (abc_loose_probe_data_row
                        (abc_cost_data_to_loose_probe_data d))
                     (abc_loose_probe_data_col
                        (abc_cost_data_to_loose_probe_data d))
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i
                        (abc_loose_probe_data_first
                           (abc_cost_data_to_loose_probe_data d)))) =
                rmatrix_1 (integer_mod_ring p)
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_data; abc_cost_data_residue; abc_loose_probe_data] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `~(abc_cost_data_plus_set (d:(A,num)abc_cost_data) = {})` (X_CHOOSE_TAC
    `b0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `\j:num. (b0:idx)`] o
    REWRITE_RULE[abc_decoder_has_decode]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dec:(num->idx)#idx->(num->idx)#idx->int`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`i:num`;
         `\j:num. abc_cost_data_residue_fplus (res:(A)abc_cost_data_residue) i j b0`;
         `{}:num->bool`]))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CARD_CLAUSES; RMATRIX_ENTRY; REAL_LE_MUL; abc_scale_beta;
      REAL_LE_DIV; REAL_POW_LE];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker (integer_mod_ring p) {j | j < abc_scale_n sc}
      (\j. abc_cost_data_residue_b (res:(A)abc_cost_data_residue))
      (\j. abc_cost_data_residue_b res)
      (\j. rmatrix_mul (integer_mod_ring p) (abc_cost_data_residue_b res)
             (abc_cost_data_residue_v res) (abc_cost_data_residue_b res)
             (abc_cost_data_residue_pi res)
             (abc_cost_data_residue_fplus res i j b0)) =
    rmatrix_1 (integer_mod_ring p)
      (cartesian_product {j | j < abc_scale_n sc}
         (\j. abc_cost_data_residue_b res))`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `{j:num | j < abc_scale_n sc}`;
                   `\j:num. abc_cost_data_residue_b (res:(A)abc_cost_data_residue)`]
      TR_MATRIX_APPROX_PI_KRONECKER_ONE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[TR_MATRIX_KRONECKER_ONE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
     g ==> a /\ b /\ c /\ d /\ e /\ f ==> h`]
    ABC_COST_LEFT_INVERSE_OF_KRONECKER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARTESIAN_PRODUCT_EQ_EMPTY; FINITE_CARTESIAN_PRODUCT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT];
      SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX; RMATRIX_ENTRY];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RMATRIX_ENTRY]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:idx->idx->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:idx->idx->int` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN ASM_SMT_TAC[RING_SUM_EQ;
    RMATRIX_MAP_COMPONENT]);;

let ABC_COST_DATA_BASIC_SURJ_LEMMA = prove
 (`!(r:A ring) p (f:A->int).
        ring_homomorphism (r,integer_mod_ring p) f /\ ~(p = 0)
        ==> IMAGE f (ring_carrier r) = ring_carrier (integer_mod_ring p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:int` THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_of_num (r:A ring) (num_of_int x)` THEN
  ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM; INTEGER_MOD_RING_OF_NUM;
    INT_REM_EQ_SELF]);;

let ABC_COST_DATA_LEFT_INV_FIRST = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i.
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_decodable k sc d /\ i < abc_scale_big_n sc
        ==> ?B. B IN rmatrix k
                       (abc_loose_probe_data_col
                          (abc_cost_data_to_loose_probe_data d))
                       (abc_loose_probe_data_row
                          (abc_cost_data_to_loose_probe_data d)) /\
                rmatrix_mul k
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_row
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  B
                  (abc_loose_probe_data_probe
                     (abc_cost_data_to_loose_probe_data d) i
                     (abc_loose_probe_data_first
                        (abc_cost_data_to_loose_probe_data d))) =
                rmatrix_1 k
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ee0:num` (MP_TAC o SPEC `0`) o
    REWRITE_RULE[abc_cost_data_decodable]) THEN
  REWRITE_TAC[LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN
    `res:(A)abc_cost_data_residue` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL ABC_COST_DATA_RESIDUE_LEFT_INV_FIRST_RED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:idx->idx->int` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_cost_data; abc_cost_data_residue;
                              abc_loose_probe_data]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `integer_mod_ring p`; `k:A ring`;
    `abc_cost_data_residue_red (res:(A)abc_cost_data_residue)`; `\x:A. x`;
    `abc_loose_probe_data_row
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
    `abc_loose_probe_data_col
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
    `abc_loose_probe_data_probe
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data)) i
       (abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))`;
    `B0:idx->idx->int`] ABC_COST_LEFT_INVERSE_DETECT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_COST_DATA_BASIC_SURJ_LEMMA; PRIME_IMP_NZ; ring_of_integers;
     RING_HOMOMORPHISM_INCLUSION; FIELD_INTEGER_MOD_RING; field; RMATRIX_ENTRY];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:idx->idx->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C:idx->idx->A` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN ASM_SMT_TAC[RING_SUM_EQ;
    RMATRIX_MAP_COMPONENT]);;

let ABC_COST_DATA_LEFT_INV_DIFF = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i l.
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_decodable k sc d /\ i < abc_scale_big_n sc /\
        l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        ~(l = abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d))
        ==> ?B. B IN rmatrix k
                       (abc_loose_probe_data_col
                          (abc_cost_data_to_loose_probe_data d))
                       (abc_loose_probe_data_row
                          (abc_cost_data_to_loose_probe_data d)) /\
                rmatrix_mul k
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_row
                     (abc_cost_data_to_loose_probe_data d))
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))
                  B
                  (rmatrix_sub k
                     (abc_loose_probe_data_row
                        (abc_cost_data_to_loose_probe_data d))
                     (abc_loose_probe_data_col
                        (abc_cost_data_to_loose_probe_data d))
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i
                        (abc_loose_probe_data_first
                           (abc_cost_data_to_loose_probe_data d)))
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i l)) =
                rmatrix_1 k
                  (abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d))`,
  ASM_SMT_TAC[ABC_COST_DATA_LEFT_INV_FIRST; ABC_COST_LEFT_INVERSE_SUB; abc_cost_data;
    abc_loose_probe_data; RING_CARRIER_SUBRING_GENERATED_SUBSET; ring_of_integers;
    RMATRIX_ENTRY]);;
