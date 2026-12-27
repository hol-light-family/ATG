(* ========================================================================= *)
(* Identity and coefficient extraction.  The finite normal-product matrices  *)
(* agree with the mixed normal Laurent polynomials; the supercommutator of   *)
(* the two field blocks is a single sum over the matchings; the complete     *)
(* matchings give the signed Pascal determinant (Laplace expansion), the     *)
(* others are cleared by (1 - T)^L.  This proves the Laurent crossing        *)
(* identity; extracting the two homogeneous field modes at a fixed energy    *)
(* gives the truncated integral identity, and from that the integral         *)
(* coefficient identity of the fermion pairing and the block modes           *)
(* follows.  Part of the shifted crossing proof.                             *)
(*                                                                           *)
(*   tr_shared_spectral_books_fermion_field_word side s                      *)
(*                     the increasing word of the modes of s, tagged with    *)
(*                     the variable side                                     *)
(*   tr_shared_spectral_books_fermion_field_matrix n side s                  *)
(*                     its normal product with n modes                       *)
(*   tr_shared_spectral_books_fermion_full_contractions rg kappa l r         *)
(*                     the contribution of the complete matchings            *)
(*                                                                           *)
(* Main results; the second is proved from the first and the third from the  *)
(* second, and the third is what the files that load this one cite.  The     *)
(* weight of a state, the Fock states for n (the subsets of {r | r < n}),    *)
(* the pairing and the order are tr_shared_spectral_books_fermion_weight,    *)
(* _fock_state, _pairing, _order.                                            *)
(* TR_SHARED_SPECTRAL_BOOKS_FERMION_LAURENT_CROSSING_IDENTITY                *)
(*     for finite i, j, a, b with i nonempty, CARD i = CARD j and a, b of    *)
(*     equal weight, and an integer s, there is n0 such that for all         *)
(*     n >= n0 with a and b Fock states for n the coefficient of T^s in      *)
(*       (1 - T)^l (X Y - (-1)^(CARD i * CARD j) Y X) a b                    *)
(*     is the pairing of i and j times (if a = b then 1 else 0); here X      *)
(*     and Y are tr_shared_spectral_books_fermion_field_matrix n F i and     *)
(*     tr_shared_spectral_books_fermion_field_matrix n T j (the sides are    *)
(*     the truth values F and T), the products are those of matrices over    *)
(*     the Fock states for n with entries in the Laurent ring, and l is      *)
(*     the order of the weights of i and j                                   *)
(* TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_IDENTITY                       *)
(*     for finite i, j, x, y with i nonempty and CARD i = CARD j, and an     *)
(*     integer s, there is n0 such that for all n >= n0                      *)
(*       tr_shared_spectral_books_fermion_pairing i j *                      *)
(*       (if x = y then 1 else 0) =                                          *)
(*       tr_shared_spectral_books_fermion_truncated_rhs i j x y s n          *)
(* TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFFICIENT_IDENTITY_PAIRING_BLOCK_MODE  *)
(*     tr_shared_spectral_books_fermion_coefficient_identity holds of        *)
(*     tr_shared_spectral_books_fermion_pairing and                          *)
(*     tr_shared_spectral_books_fermion_block_mode                           *)
(*                                                                           *)
(* Auxiliary lemmas: TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MATRIX_APPLY,   *)
(* _FIELD_MATRIX_APPLY, the supercommutator expansion                        *)
(* (_SUPERCOMMUTATOR_APPLY), the complete matchings and their determinant    *)
(* (_FULL_CONTRACTIONS_DET), _COEFF_FIELD_PAIR, _COEFF_SUPERCOMM.            *)
(*                                                                           *)
(* Arithmetic: num and int. The file sets prioritize_int() in its preamble   *)
(* and annotates the types of its numeric variables anyway.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_shared_spectral_books_kernel.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The field words and their matrices.                                       *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_field_word = new_definition
 `tr_shared_spectral_books_fermion_field_word (side:bool) (s:num->bool) =
        MAP (\i. (side,i)) (tr_shared_spectral_books_fermion_sort s)`;;

let tr_shared_spectral_books_fermion_field_matrix = new_definition
 `tr_shared_spectral_books_fermion_field_matrix (n:num) (side:bool) (s:num->bool) =
        tr_shared_spectral_books_fermion_normal
          tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_creation_field n)
          (tr_shared_spectral_books_fermion_annihilation_field n)
          (tr_shared_spectral_books_fermion_field_word side s)`;;

(* ------------------------------------------------------------------------- *)
(* The complete matchings.                                                   *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_full_contractions = new_definition
 `tr_shared_spectral_books_fermion_full_contractions
     (rg:A ring) (kappa:B->B->A) (l:B list) (r:B list) =
  ring_sum rg (tr_shared_spectral_books_fermion_matching l r)
    (\m. if tr_shared_spectral_books_fermion_matching_residual l r m = []
         then tr_shared_spectral_books_fermion_matching_weight rg kappa l r m
         else ring_0 rg)`;;

(* ------------------------------------------------------------------------- *)
(* The equal-energy Laurent coefficient of the finite fermionic              *)
(* supercommutator.                                                          *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_FOCK_RESTRICT = prove
 (`!(rg:A ring) (n:num) (x:num->bool) (g:num->A).
        x IN tr_shared_spectral_books_fermion_fock_state n
        ==> ring_sum rg {r:num | r < n} (\r. if r IN x then g r else ring_0 rg) =
            ring_sum rg x g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `x IN tr_shared_spectral_books_fermion_fock_state n` THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state; IN_ELIM_THM] THEN SET_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MUL_APPLY = prove
 (`!(n:num) (f:bool#num) (b:(num->bool)->(num->bool)->int->int) (x:num->bool) (y:num->bool).
        b IN rmatrix tr_shared_spectral_books_laurent_ring
               (tr_shared_spectral_books_fermion_fock_state n)
               (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_creation_field n f) b x y =
            ring_sum tr_shared_spectral_books_laurent_ring x
              (\r. ring_mul tr_shared_spectral_books_laurent_ring
                     (ring_mul tr_shared_spectral_books_laurent_ring
                        (tr_shared_spectral_books_fermion_creation_coeff f r)
                        (tr_shared_spectral_books_laurent_mono
                           (tr_shared_spectral_books_fermion_wedge_sign r x) (&0)))
                     (b (x DELETE r) y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MSUM] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_RIGHT; FINITE_NUMSEG_LT; RMATRIX_CMUL;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX;
               tr_shared_spectral_books_fermion_creation_coeff;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`; `n:num`; `x:num->bool`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_FOCK_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `r:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_LCMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_RMATRIX;
               tr_shared_spectral_books_fermion_creation_coeff;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_MUL_APPLY] THEN
  ASM_SMT_TAC[RMATRIX_ENTRY; TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE;
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_OF_INT; RING_MUL_ASSOC; RING_MUL_RZERO;
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_MUL_AC1 = prove
 (`!(rg:A ring) a b w.
        a IN ring_carrier rg /\ b IN ring_carrier rg /\ w IN ring_carrier rg
        ==> ring_mul rg a (ring_mul rg b w) = ring_mul rg (ring_mul rg a w) b`,
  REPEAT STRIP_TAC THEN TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MUL_ANNIHILATION_FIELD_APPLY = prove
 (`!(n:num) (f:bool#num) (b:(num->bool)->(num->bool)->int->int) (x:num->bool) (y:num->bool).
        b IN rmatrix tr_shared_spectral_books_laurent_ring
               (tr_shared_spectral_books_fermion_fock_state n)
               (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              b (tr_shared_spectral_books_fermion_annihilation_field n f) x y =
            ring_sum tr_shared_spectral_books_laurent_ring y
              (\r. ring_mul tr_shared_spectral_books_laurent_ring
                     (ring_mul tr_shared_spectral_books_laurent_ring
                        (tr_shared_spectral_books_fermion_annihilation_coeff f r)
                        (tr_shared_spectral_books_laurent_mono
                           (tr_shared_spectral_books_fermion_wedge_sign r y) (&0)))
                     (b x (y DELETE r)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_MSUM] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_MUL_LEFT; FINITE_NUMSEG_LT; RMATRIX_CMUL;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX;
               tr_shared_spectral_books_fermion_annihilation_coeff;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MSUM_COMPONENT] THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`; `n:num`; `y:num->bool`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_FOCK_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `r:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RMATRIX_MUL_RCMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_RMATRIX;
               tr_shared_spectral_books_fermion_annihilation_coeff;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_MUL_ANNIHILATION_APPLY] THEN
  ASM_SMT_TAC[RMATRIX_ENTRY; TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE;
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_OF_INT; TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_MUL_AC1;
    RING_MUL_RZERO; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MATRIX_APPLY = prove
 (`!(n:num) (l:(bool#num)list) (x:num->bool) (y:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_creation_field n)
              (tr_shared_spectral_books_fermion_annihilation_field n) l x y =
            tr_shared_spectral_books_fermion_mixed_normal l x y`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [SIMP_TAC[tr_shared_spectral_books_fermion_normal; RMATRIX_1_COMPONENT;
             tr_shared_spectral_books_fermion_mixed_normal];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2 tr_shared_spectral_books_fermion_normal;
              CONJUNCT2 tr_shared_spectral_books_fermion_mixed_normal] THEN
  ASM_SIMP_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_CMUL_COMPONENT] THEN
  SUBGOAL_THEN
   `tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
      (tr_shared_spectral_books_fermion_fock_state n)
      (tr_shared_spectral_books_fermion_creation_field n)
      (tr_shared_spectral_books_fermion_annihilation_field n) t IN
    rmatrix tr_shared_spectral_books_laurent_ring
      (tr_shared_spectral_books_fermion_fock_state n)
      (tr_shared_spectral_books_fermion_fock_state n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_RMATRIX;
                TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_RMATRIX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_MUL_APPLY;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MUL_ANNIHILATION_FIELD_APPLY] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_SIGN] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE];
    AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_DELETE]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_SUPERCOMMUTATOR_APPLY = prove
 (`!(n:num) (l:(bool#num)list) (r:(bool#num)list) (x:num->bool) (y:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> ring_sub tr_shared_spectral_books_laurent_ring
              (rmatrix_mul tr_shared_spectral_books_laurent_ring
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_fock_state n)
                 (tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_creation_field n)
                    (tr_shared_spectral_books_fermion_annihilation_field n) l)
                 (tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_creation_field n)
                    (tr_shared_spectral_books_fermion_annihilation_field n) r) x y)
              (ring_mul tr_shared_spectral_books_laurent_ring
                 (tr_shared_spectral_books_laurent_mono
                    ((--(&1):int) pow (LENGTH l * LENGTH r)) (&0))
                 (rmatrix_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_creation_field n)
                       (tr_shared_spectral_books_fermion_annihilation_field n) r)
                    (tr_shared_spectral_books_fermion_normal tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_creation_field n)
                       (tr_shared_spectral_books_fermion_annihilation_field n) l) x y)) =
            ring_sum tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_matching l r)
              (\m. ring_mul tr_shared_spectral_books_laurent_ring
                     (ring_sub tr_shared_spectral_books_laurent_ring
                        (tr_shared_spectral_books_fermion_matching_weight
                           tr_shared_spectral_books_laurent_ring
                           (tr_shared_spectral_books_fermion_contraction_polynomial n) l r m)
                        (tr_shared_spectral_books_fermion_matching_weight
                           tr_shared_spectral_books_laurent_ring
                           (\f g. ring_neg tr_shared_spectral_books_laurent_ring
                                    (tr_shared_spectral_books_fermion_contraction_polynomial
                                       n g f)) l r m))
                     (tr_shared_spectral_books_fermion_mixed_normal
                        (tr_shared_spectral_books_fermion_matching_residual l r m) x y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_NORMAL_MUL_NORMAL] THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`;
                 `tr_shared_spectral_books_fermion_fock_state n`;
                 `tr_shared_spectral_books_fermion_creation_field n`;
                 `tr_shared_spectral_books_fermion_annihilation_field n`;
                 `tr_shared_spectral_books_fermion_contraction_polynomial n`;
                 `r:(bool#num)list`; `l:(bool#num)list`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_REVERSE) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_ANTICOMMUTE;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_ANTICOMMUTE] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `rmatrix_cmul tr_shared_spectral_books_laurent_ring
      (tr_shared_spectral_books_fermion_fock_state n)
      (tr_shared_spectral_books_fermion_fock_state n)
      (ring_pow tr_shared_spectral_books_laurent_ring
         (ring_neg tr_shared_spectral_books_laurent_ring
            (ring_1 tr_shared_spectral_books_laurent_ring))
         (LENGTH (r:(bool#num)list) * LENGTH (l:(bool#num)list)))`) THEN
  SIMP_TAC[RMATRIX_CMUL_ASSOC; RING_POW; RING_NEG; RING_1;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_RMATRIX;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SQUARE; RMATRIX_CMUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RMATRIX_CMUL_COMPONENT; TR_SHARED_SPECTRAL_BOOKS_FERMION_WICK_SUM_COMPONENT] THEN
  REWRITE_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_LAURENT_SIGN] THEN
  SUBST1_TAC(ARITH_RULE `LENGTH (r:(bool#num)list) * LENGTH (l:(bool#num)list) =
                         LENGTH l * LENGTH r`) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_NEG; RING_1; RING_SUM] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SQUARE] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_SUM; TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MATRIX_APPLY;
    RING_SUM_SUB; TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING; RING_MUL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RING_NEG;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER; RING_SUM_EQ; RING_SUB_RDISTRIB]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_SUC = prove
 (`!c. (\j. if j < SUC c then SUC j else if j = SUC c then 0 else j) =
       (\j. if j < c then SUC j else if j = c then 0 else j) o swap(c,SUC c)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; swap] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `j:num = c` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j = SUC c` THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_PERMUTES = prove
 (`!c. (\j. if j < c then SUC j else if j = c then 0 else j) permutes {i:num | i <= c}`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN `(\j. if j < 0 then SUC j else if j = 0 then 0 else j) = I`
     SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; I_THM; CONJUNCT1 LT] THEN MESON_TAC[];
      REWRITE_TAC[PERMUTES_I]];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_SUC] THEN
  MATCH_MP_TAC PERMUTES_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_SWAP THEN REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
    MATCH_MP_TAC PERMUTES_SUBSET THEN
    EXISTS_TAC `{i:num | i <= c}` THEN ASM_SMT_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_SIGN = prove
 (`!(rg:A ring) c.
        ring_sign rg (\j. if j < c then SUC j else if j = c then 0 else j) =
        ring_pow rg (ring_neg rg (ring_1 rg)) c`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `(\j. if j < 0 then SUC j else if j = 0 then 0 else j) = I`
     SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; I_THM; CONJUNCT1 LT] THEN MESON_TAC[];
      REWRITE_TAC[RING_SIGN_I; ring_pow]];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_SUC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SIGN_COMPOSE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PERMUTATION_SWAP] THEN REWRITE_TAC[PERMUTATION_PERMUTES] THEN
    EXISTS_TAC `{i:num | i <= c}` THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_PERMUTES] THEN
    REWRITE_TAC[FINITE_NUMSEG_LE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RING_SIGN_SWAP; ARITH_RULE `~(c = SUC c)`;
                  TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LAPLACE_ERASE = prove
 (`!(rg:A ring) n (f:num->num->A).
     (!i j. i < SUC n /\ j < SUC n ==> f i j IN ring_carrier rg)
     ==> ring_det rg {i | i < SUC n} f =
         ring_sum rg {j | j < SUC n}
           (\j. ring_mul rg
                  (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j) (f 0 j))
                  (ring_det rg {i | i < n}
                     (\i k. f (SUC i) (if k < j then k else SUC k))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < SUC n} = 0 INSERT IMAGE SUC {i | i < n}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; num_CASES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_LAPLACE_INSERT o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IN_IMAGE; NOT_SUC; IN_INSERT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_DET_REINDEX; FINITE_NUMSEG_LT; SUC_INJ] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SWAP_REFL; I_THM; RING_SIGN_SWAP; ring_pow; CONJUNCT1 LT] THEN
    SUBGOAL_THEN `(f:num->num->A) 0 0 IN ring_carrier rg` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`rg:A ring`; `{i:num | i < n}`;
                   `\i k. (f:num->num->A) (SUC i) (SUC k)`] RING_DET) THEN
    SPEC_TAC(`ring_det (rg:A ring) {i:num | i < n} (\i k. (f:num->num->A) (SUC i) (SUC k))`,
             `d:A`) THEN
    REPEAT STRIP_TAC THEN TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[RING_SIGN_SWAP; NOT_SUC; TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_SUC] THEN
  SUBGOAL_THEN
   `ring_det (rg:A ring) {i:num | i < n} (\i j. (f:num->num->A) (SUC i) (swap(0,SUC bb) (SUC j))) =
    ring_det rg {i | i < n}
      (\i j. (\i k. f (SUC i) (if k < SUC bb then k else SUC k)) i
               ((\j. if j < bb then SUC j else if j = bb then 0 else j) j))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_DET_EQ; swap];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_PERMUTE_COLUMNS o rand o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN MATCH_MP_TAC PERMUTES_SUBSET THEN
    EXISTS_TAC `{i:num | i <= bb}` THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_PERMUTES; SUBSET; IN_ELIM_THM] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CYCLE_SIGN] THEN
  SUBGOAL_THEN `(f:num->num->A) 0 (SUC bb) IN ring_carrier rg` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_NIL = prove
 (`!(rg:A ring) (kappa:B->B->A) (r:B list).
        tr_shared_spectral_books_fermion_full_contractions rg kappa [] r =
        if r = [] then ring_1 rg else ring_0 rg`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_full_contractions;
              tr_shared_spectral_books_fermion_matching; RING_SUM_SING;
              tr_shared_spectral_books_fermion_matching_residual;
              tr_shared_spectral_books_fermion_matching_weight] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `r:B list = []` THEN ASM_REWRITE_TAC[RING_0; RING_1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_CONS = prove
 (`!(rg:A ring) (kappa:B->B->A) (x:B) (l:B list) (r:B list).
        (!x y. kappa x y IN ring_carrier rg)
        ==> tr_shared_spectral_books_fermion_full_contractions rg kappa (CONS x l) r =
            ring_sum rg {j | j < LENGTH r}
              (\j. ring_mul rg
                     (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (LENGTH l))
                        (ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) j)
                           (kappa x (EL j r))))
                     (tr_shared_spectral_books_fermion_full_contractions rg kappa l
                        (tr_shared_spectral_books_fermion_erase_idx j r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_full_contractions] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_SUM_MATCHING_CONS o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_matching_residual;
              tr_shared_spectral_books_fermion_matching_weight; HD; TL; NOT_CONS_NIL;
              option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
              LET_DEF; LET_END_DEF; RING_SUM_0] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_ADD_LZERO o lhand o snd) THEN
  REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN CONJ_TAC THENL
     [TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[];
      ASM_SMT_TAC[RING_0; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:(num option)list` THEN DISCH_TAC THEN
  BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EL_ERASE_IDX = prove
 (`!(r:B list) (j:num) (k:num).
        j < LENGTH r /\ k < LENGTH r - 1
        ==> EL k (tr_shared_spectral_books_fermion_erase_idx j r) =
            EL (if k < j then k else SUC k) r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_erase_idx; num_CASES; EL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_DET = prove
 (`!(rg:A ring) (kappa:B->B->A) n (l:B list) (r:B list).
        (!x y. kappa x y IN ring_carrier rg) /\ LENGTH l = n /\ LENGTH r = n
        ==> tr_shared_spectral_books_fermion_full_contractions rg kappa l r =
            ring_mul rg (ring_pow rg (ring_neg rg (ring_1 rg)) (binom(n,2)))
              (ring_det rg {i | i < n} (\i j. kappa (EL i l) (EL j r)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LENGTH_EQ_NIL; TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_NIL] THEN
    REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; RING_DET_EMPTY] THEN
    REWRITE_TAC[ARITH_RULE `2 = SUC 1`; binom; ring_pow] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ] THEN
  X_GEN_TAC `r:B list` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_CONS] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LAPLACE_ERASE] THEN
  SUBGOAL_THEN `binom(SUC n,2) = binom(n,2) + n` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = SUC 1`; binom; BINOM_1] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_SIGN_ADD] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
     [TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      TR_SHARED_SPECTRAL_BOOKS_FERMION_MEMB_SIMP_TAC[RING_DET]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:B list`;
    `tr_shared_spectral_books_fermion_erase_idx j (r:B list)`]) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_ERASE_IDX; SUC_SUB1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_det (rg:A ring) {i | i < n}
      (\i j'. (kappa:B->B->A) (EL i t)
                 (EL j' (tr_shared_spectral_books_fermion_erase_idx j (r:B list)))) =
    ring_det rg {i | i < n}
      (\i k. kappa (EL (SUC i) (CONS h t)) (EL (if k < j then k else SUC k) r))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_DET_EQ; EL; TR_SHARED_SPECTRAL_BOOKS_FERMION_EL_ERASE_IDX];
    ALL_TAC] THEN
  REWRITE_TAC[EL; HD; TL] THEN
  TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_FIELD_WORD = prove
 (`!(side:bool) (s:num->bool).
        LENGTH (tr_shared_spectral_books_fermion_field_word side s) = CARD s`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_field_word; LENGTH_MAP;
              tr_shared_spectral_books_fermion_sort; LENGTH_LIST_OF_SEQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EL_FIELD_WORD = prove
 (`!(side:bool) (s:num->bool) i.
        i < CARD s
        ==> EL i (tr_shared_spectral_books_fermion_field_word side s) =
            (side, tr_shared_spectral_books_fermion_order_emb s i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_field_word] THEN
  ASM_SIMP_TAC[EL_MAP; tr_shared_spectral_books_fermion_sort; LENGTH_LIST_OF_SEQ;
               EL_LIST_OF_SEQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_IPRODUCT_SIGN = prove
 (`!(s:A->bool) (g:A->num).
        FINITE s ==> iproduct s (\a. (--(&1):int) pow (g a)) = (--(&1)) pow (nsum s g)`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`s:A->bool`, `s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IPRODUCT_CLAUSES; NSUM_CLAUSES; INT_POW; INT_POW_ADD]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_NSUM_ORDER_EMB = prove
 (`!s:num->bool.
        FINITE s
        ==> nsum {a:num | a < CARD s} (tr_shared_spectral_books_fermion_order_emb s) =
            nsum s (\i. i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_ORDER_EMB) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM(ASSUME
   `IMAGE (tr_shared_spectral_books_fermion_order_emb s) {i:num | i < CARD s} = s`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
  ASM_SMT_TAC[LT_CASES; o_DEF; ETA_AX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_PAIRING = prove
 (`!(i:num->bool) (j:num->bool).
        FINITE i /\ FINITE j /\ CARD i = CARD j
        ==> tr_shared_spectral_books_fermion_full_contractions integer_ring
              (\f g. tr_shared_spectral_books_fermion_kernel_numerator (SND f) (SND g))
              (tr_shared_spectral_books_fermion_field_word F i)
              (tr_shared_spectral_books_fermion_field_word T j) =
            tr_shared_spectral_books_fermion_pairing i j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `\(f:bool#num) (g:bool#num). tr_shared_spectral_books_fermion_kernel_numerator (SND f) (SND g)`;
                 `CARD(i:num->bool)`;
                 `tr_shared_spectral_books_fermion_field_word F i`;
                 `tr_shared_spectral_books_fermion_field_word T j`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_FIELD_WORD; INTEGER_RING; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_INTEGER_SIGN] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pairing;
              tr_shared_spectral_books_fermion_pairing_sign;
              tr_shared_spectral_books_fermion_state_minor] THEN
  REWRITE_TAC[SYM(ASSUME `CARD(i:num->bool) = CARD(j:num->bool)`); INTEGER_RING] THEN
  SUBGOAL_THEN
   `ring_det integer_ring {a:num | a < CARD(i:num->bool)}
      (\a b. tr_shared_spectral_books_fermion_kernel_numerator
               (SND (EL a (tr_shared_spectral_books_fermion_field_word F i)))
               (SND (EL b (tr_shared_spectral_books_fermion_field_word T (j:num->bool))))) =
    ring_det integer_ring {a:num | a < CARD i}
      (\a b. ring_mul integer_ring
               ((--(&1):int) pow (tr_shared_spectral_books_fermion_order_emb i a))
               (&(binom(tr_shared_spectral_books_fermion_order_emb i a +
                        tr_shared_spectral_books_fermion_order_emb j b,
                        tr_shared_spectral_books_fermion_order_emb i a))))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_DET_EQ; TR_SHARED_SPECTRAL_BOOKS_FERMION_EL_FIELD_WORD;
     INTEGER_RING; tr_shared_spectral_books_fermion_kernel_numerator];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_ROWS_MUL o rand o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_RING; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_RING_PRODUCT] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_IPRODUCT_SIGN; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_NSUM_ORDER_EMB] THEN
  REWRITE_TAC[INT_POW_ADD; INT_MUL_ASSOC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_MAP_TAG = prove
 (`!(side:bool) (l:num list).
        tr_shared_spectral_books_fermion_word_weight SND (MAP (\i. (side,i)) l) =
        tr_shared_spectral_books_fermion_list_weight l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; tr_shared_spectral_books_fermion_word_weight;
                  tr_shared_spectral_books_fermion_list_weight]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_FIELD_WORD = prove
 (`!(side:bool) (s:num->bool).
        FINITE s
        ==> tr_shared_spectral_books_fermion_word_weight SND
              (tr_shared_spectral_books_fermion_field_word side s) =
            tr_shared_spectral_books_fermion_weight s`,
  SIMP_TAC[tr_shared_spectral_books_fermion_field_word;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_MAP_TAG;
           TR_SHARED_SPECTRAL_BOOKS_FERMION_LIST_WEIGHT_SORT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_FIELD_WORD = prove
 (`!(side:bool) (s:num->bool) (f:bool#num).
        MEM f (tr_shared_spectral_books_fermion_field_word side s) ==> FST f = side`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_field_word; MEM_MAP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FST]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_MUL_SUB_DISTRIB = prove
 (`!(rg:A ring) c a b p.
        c IN ring_carrier rg /\ a IN ring_carrier rg /\ b IN ring_carrier rg /\
        p IN ring_carrier rg
        ==> ring_mul rg c (ring_mul rg (ring_sub rg a b) p) =
            ring_sub rg (ring_mul rg c (ring_mul rg a p)) (ring_mul rg c (ring_mul rg b p))`,
  REPEAT STRIP_TAC THEN TR_SHARED_SPECTRAL_BOOKS_FERMION_SCALAR_RING_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_LAURENT_CROSSING_IDENTITY = prove
 (`!(i:num->bool) (j:num->bool) (a:num->bool) (b:num->bool) (s:int).
     FINITE i /\ FINITE j /\ FINITE a /\ FINITE b /\
     ~(i = {}) /\ CARD i = CARD j /\
     tr_shared_spectral_books_fermion_weight a =
     tr_shared_spectral_books_fermion_weight b
     ==> ?n0. !n.
           n0 <= n /\
           a IN tr_shared_spectral_books_fermion_fock_state n /\
           b IN tr_shared_spectral_books_fermion_fock_state n
           ==> ring_mul tr_shared_spectral_books_laurent_ring
                 (tr_shared_spectral_books_laurent_clear
                    (tr_shared_spectral_books_fermion_order
                       (tr_shared_spectral_books_fermion_weight i)
                       (tr_shared_spectral_books_fermion_weight j)))
                 (ring_sub tr_shared_spectral_books_laurent_ring
                    (rmatrix_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_field_matrix n F i)
                       (tr_shared_spectral_books_fermion_field_matrix n T j) a b)
                    (ring_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_laurent_mono
                          ((--(&1):int) pow (CARD i * CARD j)) (&0))
                       (rmatrix_mul tr_shared_spectral_books_laurent_ring
                          (tr_shared_spectral_books_fermion_fock_state n)
                          (tr_shared_spectral_books_fermion_fock_state n)
                          (tr_shared_spectral_books_fermion_fock_state n)
                          (tr_shared_spectral_books_fermion_field_matrix n T j)
                          (tr_shared_spectral_books_fermion_field_matrix n F i)
                          a b)))
                 s =
               tr_shared_spectral_books_fermion_pairing i j *
               (if a = b then &1 else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(tr_shared_spectral_books_fermion_field_word F (i:num->bool) = []) /\
    (!f. MEM f (tr_shared_spectral_books_fermion_field_word F (i:num->bool)) ==> ~FST f) /\
    (!g. MEM g (tr_shared_spectral_books_fermion_field_word T (j:num->bool)) ==> FST g)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL; TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_FIELD_WORD] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    MESON_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_FIELD_WORD];
    ALL_TAC] THEN
  MP_TAC(GEN `m:(num option)list` (ISPECL
   [`tr_shared_spectral_books_fermion_field_word F (i:num->bool)`;
    `tr_shared_spectral_books_fermion_field_word T (j:num->bool)`;
    `m:(num option)list`; `a:num->bool`; `b:num->bool`; `s:int`]
   TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_EVENTUALLY_CLEAR_TERM)) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_FIELD_WORD;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_FIELD_WORD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] FINITE_EVENTUALLY_FORALL)) THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN EXISTS_TAC `n0:num` THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_field_matrix] THEN
  MP_TAC(ISPECL
   [`n:num`; `tr_shared_spectral_books_fermion_field_word F (i:num->bool)`;
    `tr_shared_spectral_books_fermion_field_word T (j:num->bool)`; `a:num->bool`; `b:num->bool`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_SUPERCOMMUTATOR_APPLY) THEN
  ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_LENGTH_FIELD_WORD] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rator o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING;
                TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
    SIMP_TAC[RING_SUB; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RING_NEG;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM o
    rator o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_MATCHING] THEN GEN_TAC THEN
    DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR] THEN MATCH_MP_TAC RING_MUL THEN
    SIMP_TAC[RING_SUB; TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RING_NEG;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
             TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_FERMION_FULL_CONTRACTIONS_PAIRING] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_full_contractions; INTEGER_RING_SUM;
              INTEGER_RING] THEN
  REWRITE_TAC[GSYM ISUM_RMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `m:(num option)list` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_RING_MUL_SUB_DISTRIB;
               TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RING_NEG;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_SUB_APPLY] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:(num option)list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Laurent identity at equal weights gives the truncated integral        *)
(* identity at all weights.                                                  *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MATRIX_APPLY = prove
 (`!(n:num) (side:bool) (s:num->bool) (x:num->bool) (y:num->bool).
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> tr_shared_spectral_books_fermion_field_matrix n side s x y =
            tr_shared_spectral_books_laurent_mono
              (tr_shared_spectral_books_fermion_block_mode s
                 (tr_shared_spectral_books_fermion_mode_degree
                    (tr_shared_spectral_books_fermion_sort s) x y) x y)
              (tr_shared_spectral_books_fermion_field_exponent side
                 (tr_shared_spectral_books_fermion_mode_degree
                    (tr_shared_spectral_books_fermion_sort s) x y))`,
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_field_matrix;
    tr_shared_spectral_books_fermion_block_mode;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_MATRIX_APPLY;
    tr_shared_spectral_books_fermion_field_word;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_ONE_VARIABLE;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_PAIR = prove
 (`!(f:int->int) (g:int->int) (d:int) (e:int) (bb:int) (w:int).
        (!b. ~(f b = &0) ==> d = b) /\ (!b. ~(g b = &0) ==> e = b) /\
        (~(f d = &0) /\ ~(g e = &0) ==> d + e = bb)
        ==> tr_shared_spectral_books_laurent_mono (f d * g e) e w = f (bb - w) * g w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hf") (CONJUNCTS_THEN2 (LABEL_TAC "hg")
    (LABEL_TAC "hs"))) THEN
  REWRITE_TAC[tr_shared_spectral_books_laurent_mono] THEN
  ASM_SMT_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_FIELD_PAIR = prove
 (`!(n:num) (i:num->bool) (j:num->bool) (x1:num->bool) (y1:num->bool)
    (x2:num->bool) (y2:num->bool) (ll:num) (w:int).
        x1 IN tr_shared_spectral_books_fermion_fock_state n /\
        y1 IN tr_shared_spectral_books_fermion_fock_state n /\
        x2 IN tr_shared_spectral_books_fermion_fock_state n /\
        y2 IN tr_shared_spectral_books_fermion_fock_state n /\
        FINITE i /\ FINITE j /\
        &(tr_shared_spectral_books_fermion_weight x1) -
        &(tr_shared_spectral_books_fermion_weight y1) +
        (&(tr_shared_spectral_books_fermion_weight x2) -
         &(tr_shared_spectral_books_fermion_weight y2)) = &0 /\
        &2 * &ll + &2 = &(tr_shared_spectral_books_fermion_weight i) +
                        &(tr_shared_spectral_books_fermion_weight j)
        ==> ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_field_matrix n F i x1 y1)
              (tr_shared_spectral_books_fermion_field_matrix n T j x2 y2) w =
            tr_shared_spectral_books_fermion_block_mode i (--(&1) - &ll - w) x1 y1 *
            tr_shared_spectral_books_fermion_block_mode j w x2 y2`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MATRIX_APPLY] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_field_exponent;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL; INT_ADD_LID] THEN
  MP_TAC(SPECL [`n:num`; `x1:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE) THEN
  MP_TAC(SPECL [`n:num`; `y1:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE) THEN
  MP_TAC(SPECL [`n:num`; `x2:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE) THEN
  MP_TAC(SPECL [`n:num`; `y2:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\b. tr_shared_spectral_books_fermion_block_mode i b x1 y1`;
    `\b. tr_shared_spectral_books_fermion_block_mode j b x2 y2`;
    `tr_shared_spectral_books_fermion_mode_degree
       (tr_shared_spectral_books_fermion_sort i) x1 y1`;
    `tr_shared_spectral_books_fermion_mode_degree
       (tr_shared_spectral_books_fermion_sort j) x2 y2`;
    `--(&1) - &ll:int`; `w:int`] TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_PAIR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_block_mode] THEN
      ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_OF_LIST_MODE_NE_ZERO];
      GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_block_mode] THEN
      ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_DEGREE_OF_LIST_MODE_NE_ZERO];
      ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_BLOCK_MODE_NE_ZERO]];
    REWRITE_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MATRIX_RMATRIX = prove
 (`!(n:num) (side:bool) (s:num->bool).
        tr_shared_spectral_books_fermion_field_matrix n side s IN
        rmatrix tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_fock_state n)
          (tr_shared_spectral_books_fermion_fock_state n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_field_matrix] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_NORMAL_RMATRIX THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CREATION_FIELD_RMATRIX;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ANNIHILATION_FIELD_RMATRIX]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_PRODUCT_COEFF = prove
 (`!(n:num) (a:(num->bool)->(num->bool)->int->int) (b:(num->bool)->(num->bool)->int->int)
    (x:num->bool) (y:num->bool) (u:int).
        a IN rmatrix tr_shared_spectral_books_laurent_ring
               (tr_shared_spectral_books_fermion_fock_state n)
               (tr_shared_spectral_books_fermion_fock_state n) /\
        b IN rmatrix tr_shared_spectral_books_laurent_ring
               (tr_shared_spectral_books_fermion_fock_state n)
               (tr_shared_spectral_books_fermion_fock_state n) /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n
        ==> rmatrix_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n)
              (tr_shared_spectral_books_fermion_fock_state n) a b x y u =
            isum (tr_shared_spectral_books_fermion_fock_state n)
              (\k. ring_mul tr_shared_spectral_books_laurent_ring (a x k) (b k y) u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_FINITE_FOCK_STATE; RING_MUL; RMATRIX_ENTRY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_SUPERCOMM = prove
 (`!(n:num) (i:num->bool) (j:num->bool) (x:num->bool) (y:num->bool) (s:int).
        FINITE i /\ FINITE j /\ ~(i = {}) /\ CARD i = CARD j /\
        x IN tr_shared_spectral_books_fermion_fock_state n /\
        y IN tr_shared_spectral_books_fermion_fock_state n /\
        tr_shared_spectral_books_fermion_weight x = tr_shared_spectral_books_fermion_weight y
        ==> ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_laurent_clear
                 (tr_shared_spectral_books_fermion_order
                    (tr_shared_spectral_books_fermion_weight i)
                    (tr_shared_spectral_books_fermion_weight j)))
              (ring_sub tr_shared_spectral_books_laurent_ring
                 (rmatrix_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_fock_state n)
                    (tr_shared_spectral_books_fermion_field_matrix n F i)
                    (tr_shared_spectral_books_fermion_field_matrix n T j) x y)
                 (ring_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_laurent_mono
                       ((--(&1):int) pow (CARD i * CARD j)) (&0))
                    (rmatrix_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_fock_state n)
                       (tr_shared_spectral_books_fermion_field_matrix n T j)
                       (tr_shared_spectral_books_fermion_field_matrix n F i) x y))) s =
            tr_shared_spectral_books_fermion_truncated_rhs i j x y s n`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    TR_SHARED_SPECTRAL_BOOKS_FERMION_CLEAR_POW_MULTIPLIER_APPLY o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
    MATCH_MP_TAC RMATRIX_ENTRY THEN
    MAP_EVERY EXISTS_TAC [`tr_shared_spectral_books_fermion_fock_state n`;
                          `tr_shared_spectral_books_fermion_fock_state n`] THEN
    ASM_REWRITE_TAC[RMATRIX_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_truncated_rhs; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN BETA_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_SUB_APPLY;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL_APPLY; INT_SUB_RZERO] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATRIX_PRODUCT_COEFF;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MATRIX_RMATRIX] THEN
  REWRITE_TAC[GSYM tr_shared_spectral_books_fermion_fock_state] THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_TWO_MUL_ORDER_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `k:num->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`n:num`; `i:num->bool`; `j:num->bool`; `x:num->bool`; `k:num->bool`;
                  `k:num->bool`; `y:num->bool`;
                  `tr_shared_spectral_books_fermion_order
                     (tr_shared_spectral_books_fermion_weight i)
                     (tr_shared_spectral_books_fermion_weight j)`; `s - &a:int`]
      TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_FIELD_PAIR) THEN
    ASM_SMT_TAC[];
    AP_TERM_TAC THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `k:num->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`;
                   `tr_shared_spectral_books_fermion_field_matrix n T j x k`;
                   `tr_shared_spectral_books_fermion_field_matrix n F i k y`] RING_MUL_SYM) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RMATRIX_ENTRY THEN
      MAP_EVERY EXISTS_TAC [`tr_shared_spectral_books_fermion_fock_state n`;
                            `tr_shared_spectral_books_fermion_fock_state n`] THEN
      ASM_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FIELD_MATRIX_RMATRIX];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`n:num`; `i:num->bool`; `j:num->bool`; `k:num->bool`; `y:num->bool`;
                  `x:num->bool`; `k:num->bool`;
                  `tr_shared_spectral_books_fermion_order
                     (tr_shared_spectral_books_fermion_weight i)
                     (tr_shared_spectral_books_fermion_weight j)`; `s - &a:int`]
      TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_FIELD_PAIR) THEN
    ASM_SMT_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_OF_WEIGHT = prove
 (`!(x:num->bool) (n:num).
        FINITE x /\ tr_shared_spectral_books_fermion_weight x <= n
        ==> x IN tr_shared_spectral_books_fermion_fock_state n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_fock_state; IN_ELIM_THM; SUBSET] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:num->bool`; `r:num`] TR_SHARED_SPECTRAL_BOOKS_FERMION_MODE_LT_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_IDENTITY = prove
 (`!(i:num->bool) (j:num->bool) (x:num->bool) (y:num->bool) (s:int).
     FINITE i /\ FINITE j /\ FINITE x /\ FINITE y /\
     ~(i = {}) /\ CARD i = CARD j
     ==> ?n0. !n. n0 <= n
                  ==> tr_shared_spectral_books_fermion_pairing i j *
                      (if x = y then &1 else &0) =
                      tr_shared_spectral_books_fermion_truncated_rhs
                        i j x y s n`,
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_LAURENT_CROSSING_IDENTITY THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `tr_shared_spectral_books_fermion_weight x =
                 tr_shared_spectral_books_fermion_weight y` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`i:num->bool`; `j:num->bool`; `x:num->bool`;
                                  `y:num->bool`; `s:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
    EXISTS_TAC `n0 + tr_shared_spectral_books_fermion_weight x +
                tr_shared_spectral_books_fermion_weight y` THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FOCK_STATE_OF_WEIGHT;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFF_SUPERCOMM];
    EXISTS_TAC `0` THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_RHS_EQ_ZERO_OF_WEIGHT_NE]]);;

(* ------------------------------------------------------------------------- *)
(* The truncated identity gives the coefficient identity of the fermion      *)
(* pairing and the block modes: for large n the states of the two inner      *)
(* sums are subsets of {r | r < n}, the other subsets contribute nothing     *)
(* (weight balance of the block modes), and the multiplier vanishes above    *)
(* the order of the two weights.                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_COEFFICIENT_IDENTITY_PAIRING_BLOCK_MODE = prove
 (`tr_shared_spectral_books_fermion_coefficient_identity
     tr_shared_spectral_books_fermion_pairing
     tr_shared_spectral_books_fermion_block_mode`,
  MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_TRUNCATED_IDENTITY THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_coefficient_identity] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:num`; `e:num`; `s:int`; `i:num->bool`; `j:num->bool`;
                       `a:num->bool`; `b:num->bool`] THEN
  STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE) THEN
  MP_TAC(SPECL [`h:num`; `j:num->bool`] TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_WEIGHT_LE) THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_LABEL_NONEMPTY) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`i:num->bool`; `j:num->bool`; `a:num->bool`; `b:num->bool`; `s:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  ABBREV_TAC `nn = n0 + num_of_int(abs(&e + &h + &2 * s)) +
                   num_of_int(abs(&e + &h - &2 * s))` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nn:num`) THEN ANTS_TAC THENL
   [EXPAND_TAC "nn" THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_truncated_rhs] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `l = tr_shared_spectral_books_fermion_order
                    (tr_shared_spectral_books_fermion_weight i)
                    (tr_shared_spectral_books_fermion_weight j)` THEN
  SUBGOAL_THEN `(l:num) <= (h:num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_fermion_order];
    ALL_TAC] THEN
  SUBGOAL_THEN `&e + &h + &2 * s <= &nn /\ &e + &h - &2 * s <= &nn:int`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(0..h) = (0..l) UNION (l+1..h)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[ISUM_UNION; FINITE_NUMSEG; DISJOINT_NUMSEG; ARITH_RULE `l < l + 1`] THEN
  SUBGOAL_THEN
   `!f. isum (l+1..h) (\n. tr_shared_spectral_books_fermion_multiplier l n * f n) = &0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_EQ_0;
                 ARITH_RULE `l + 1 <= n ==> l < n`; INT_MUL_LZERO];
    REWRITE_TAC[INT_ADD_RID]] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_NUMSEG] THEN
  STRIP_TAC THEN REWRITE_TAC[ASSUME `CARD(i:num->bool) = CARD(j:num->bool)`] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `&(tr_shared_spectral_books_fermion_weight b) <= &e:int /\
                &(tr_shared_spectral_books_fermion_weight i) <= &h:int /\
                &(tr_shared_spectral_books_fermion_weight j) <= &h:int /\
                &n <= &l:int`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
  (MATCH_MP_TAC ISUM_SUPERSET THEN
   ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_STATES_SUBSET] THEN
   X_GEN_TAC `k:num->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
   SUBGOAL_THEN `FINITE(k:num->bool)` ASSUME_TAC THENL
    [ASM_MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]; ALL_TAC] THEN
   ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_EQ_OF_BLOCK_MODE_NE_ZERO;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_STATES]));;
