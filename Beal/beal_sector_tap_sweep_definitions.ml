(* ========================================================================= *)
(* The residual length certificate of a square matrix B of integers of a     *)
(* number field (beal_stap_residual: for every complex embedding a           *)
(* unipotent lower triangular operation lo, in an order of the rows given    *)
(* by rank and compatible with the depths h, such that the rows of           *)
(* lo * sigma(B), weighted by the input log-widths w, have log-length at     *)
(* most len), and the sweep entropy bound with slack d                       *)
(* (beal_stap_sweep_entropy: the price of raising the exact sector taps of   *)
(* the rows of B f from the depth t of the inputs to the depths h, in terms  *)
(* of the residual lengths).                                                 *)
(*                                                                           *)
(*   beal_stap_residual k A B h w len r      r is a certificate              *)
(*     r = (rank,lo) : (M->num)#((K->complex)->M->M->complex)                *)
(*   beal_stap_residual_rank r               the rank of r                   *)
(*   beal_stap_residual_lo r                 the operations lo of r          *)
(*   BEAL_STAP_RESIDUAL_MK                   the accessors of a pair         *)
(*   BEAL_STAP_RESIDUAL_DIAG, _TRI, _NONNEG, _NORM_SQ                        *)
(*                                           the four conditions             *)
(*   beal_stap_sweep_entropy (:A) (:I) k d   the sweep entropy bound         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field is k:K ring (number_field k is a hypothesis of the     *)
(*   theorems, not part of the definitions); its integers are ring_carrier   *)
(*   (ring_of_integers k) with the operations of k.                          *)
(* - The index set is a finite set A:M->bool of any type M in                *)
(*   beal_stap_residual and in the theorems about it (as J in                *)
(*   Beal/beal_sector_tap_box.ml, Beal/beal_sector_tap_casting.ml); FINITE A *)
(*   is a hypothesis of the theorems. The matrix is B:M->M->K, not           *)
(*   normalized (as in Beal/beal_probe_calculus_tap_matrix.ml and            *)
(*   Beal/beal_calibration_support_matrix.ml), with integral entries on A as *)
(*   a hypothesis of the theorems; h, w:M->real are used on A.               *)
(* - The embedding sigma is sg:K->complex. In the conditions of              *)
(*   beal_stap_residual, in the hypotheses for all sg and in the sums over   *)
(*   sg it ranges over complex_embeddings k (ANT/complex_embeddings.ml: the  *)
(*   ring homomorphisms k -> complex_ring, normalized outside the carrier; a *)
(*   finite set of [k:Q] elements for a number field).                       *)
(*   len:(K->complex)->M->real, and lo sg is a function M->M->complex; 1 and *)
(*   0 are Cx(&1), Cx(&0); the complex sum is vsum, the norm is norm.        *)
(* - A certificate has data (rank, lo) and four conditions over the          *)
(*   parameters B, h, w, len: the data is the pair r = (rank,lo), read by    *)
(*   the accessors beal_stap_residual_rank, beal_stap_residual_lo, and       *)
(*   beal_stap_residual k A B h w len r is the conjunction of the four       *)
(*   conditions, each restricted to sg in complex_embeddings k and to        *)
(*   indices in A. The typing of the parameters (FINITE A, B integral on A)  *)
(*   is not part of the predicate. The entry (a,b) of lo sg * sg(B) is       *)
(*   vsum A (\c. lo sg a c * sg (B c b)). The four conditions have the very  *)
(*   form of the conditions BEAL_CAL_SWEEP_DATA_VALID_DIAG, _TRI, _NORM_SQ   *)
(*   and _LEN of beal_cal_sweep_data_valid                                   *)
(*   (Beal/beal_calibration_sweep_definitions.ml), from which                *)
(*   BEAL_CAL_SWEEP_DATA_RESIDUAL of Beal/beal_calibration_sweep_noise.ml    *)
(*   builds a certificate.                                                   *)
(* - The conditions of beal_stap_residual are for sg in complex_embeddings k *)
(*   only (every ring homomorphism k -> complex_ring agrees on the carrier   *)
(*   with an element of complex_embeddings k:                                *)
(*   COMPLEX_EMBEDDINGS_RESTRICTION).                                        *)
(* - beal_stap_sweep_entropy: the series are the L:beal_series of the two    *)
(*   types A (fields of the laboratories) and I (index type), which are      *)
(*   phantom arguments (:A) (:I) of the constant (a definition cannot        *)
(*   quantify over types; the pattern of abc_cost_bonus (:A) in ABC and of   *)
(*   beal_lm_bose_laws_ask_seed in Beal/beal_bose.ml); the finite index sets *)
(*   are the finite sets A:idx->bool; the environments are the E:beal_env    *)
(*   with finite nonempty carrier. Inside the definition the letter A is the *)
(*   index set (the type variable A occurs in the type of L only).           *)
(*   The hypothesis on the filter of L is                                    *)
(*   ~beal_countable_inter_filter (FST L); f:idx->idx->K with f a x an       *)
(*   integer for a IN A and x in the carrier of E; the supremum over a in A  *)
(*   of readings R a is beal_pc_read_fsup L (\i. E) A R; the taps are        *)
(*   beal_pc_read_tap_mod; the matrix product is                             *)
(*   ring_sum k A (\b. ring_mul k (B a b) (f b x)); a bound by a constant e  *)
(*   is beal_pc_read_bound .. (\i. e).                                       *)
(* Inputs: Beal/beal_sector_tap.ml (through it the definitions of sector     *)
(* taps and the laws of the probe calculus), ANT/complex_embeddings.ml       *)
(* (complex_embeddings).                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residual length certificate.                                          *)
(* ------------------------------------------------------------------------- *)

(* The rank: specifies the earlier rows *)
let beal_stap_residual_rank = new_definition
 `beal_stap_residual_rank
    (r:(M->num)#((K->complex)->M->M->complex)) = FST r`;;

(* The lower-triangular operations furnishing small residuals *)
let beal_stap_residual_lo = new_definition
 `beal_stap_residual_lo
    (r:(M->num)#((K->complex)->M->M->complex)) = SND r`;;

(* The accessors of a pair *)
let BEAL_STAP_RESIDUAL_MK = prove
 (`!(rk:M->num) (lo:(K->complex)->M->M->complex).
        beal_stap_residual_rank (rk,lo) = rk /\
        beal_stap_residual_lo (rk,lo) = lo`,
  REWRITE_TAC[beal_stap_residual_rank; beal_stap_residual_lo]);;

(* A residual length certificate: the conjunction of the four conditions     *)
(* (BEAL_STAP_RESIDUAL_DIAG, _TRI, _NONNEG, _NORM_SQ below)                  *)
let beal_stap_residual = new_definition
 `beal_stap_residual (k:K ring) (A:M->bool) (B:M->M->K)
                     (h:M->real) (w:M->real) (len:(K->complex)->M->real)
                     (r:(M->num)#((K->complex)->M->M->complex)) <=>
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> beal_stap_residual_lo r sg a a = Cx(&1)) /\
    (!sg a b. sg IN complex_embeddings k /\ a IN A /\ b IN A /\
              ~(beal_stap_residual_lo r sg a b = Cx(&0))
              ==> a = b \/
                  beal_stap_residual_rank r b < beal_stap_residual_rank r a /\
                  h a <= h b) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A ==> &0 <= len sg a) /\
    (!sg a. sg IN complex_embeddings k /\ a IN A
            ==> sum A
                  (\b. norm(vsum A
                              (\c. beal_stap_residual_lo r sg a c *
                                   sg (B c b))) pow 2 *
                       exp(&2 * w b)) <=
                exp(&2 * len sg a))`;;

let BEAL_STAP_RESIDUAL_DIAG = prove
 (`!(k:K ring) (A:M->bool) B h w len r sg a.
        beal_stap_residual k A B h w len r /\
        sg IN complex_embeddings k /\ a IN A
        ==> beal_stap_residual_lo r sg a a = Cx(&1)`,
  ASM_SMT_TAC[beal_stap_residual]);;

let BEAL_STAP_RESIDUAL_TRI = prove
 (`!(k:K ring) (A:M->bool) B h w len r sg a b.
        beal_stap_residual k A B h w len r /\
        sg IN complex_embeddings k /\ a IN A /\ b IN A /\
        ~(beal_stap_residual_lo r sg a b = Cx(&0))
        ==> a = b \/
            beal_stap_residual_rank r b < beal_stap_residual_rank r a /\
            h a <= h b`,
  ASM_SIMP_TAC[beal_stap_residual]);;

let BEAL_STAP_RESIDUAL_NONNEG = prove
 (`!(k:K ring) (A:M->bool) B h w len r sg a.
        beal_stap_residual k A B h w len r /\
        sg IN complex_embeddings k /\ a IN A
        ==> &0 <= len sg a`,
  ASM_SMT_TAC[beal_stap_residual]);;

let BEAL_STAP_RESIDUAL_NORM_SQ = prove
 (`!(k:K ring) (A:M->bool) B h w len r sg a.
        beal_stap_residual k A B h w len r /\
        sg IN complex_embeddings k /\ a IN A
        ==> sum A
              (\b. norm(vsum A
                          (\c. beal_stap_residual_lo r sg a c *
                               sg (B c b))) pow 2 *
                   exp(&2 * w b)) <=
            exp(&2 * len sg a)`,
  ASM_SMT_TAC[beal_stap_residual]);;

(* ------------------------------------------------------------------------- *)
(* The sweep entropy bound.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The sweep entropy bound with slack parameter d (sufficiently large        *)
(* depending only on the number field). w are input log-widths, len are      *)
(* residual log-length bounds for extracting rows at each embedding after    *)
(* seeing earlier rows. The cost bound has the main term predicted by        *)
(* residual lengths, plus d^2 per row per unit of raising and an             *)
(* exponentially small fee. The types of the series are phantom arguments.   *)
let beal_stap_sweep_entropy = new_definition
 `beal_stap_sweep_entropy (aty:A->bool) (ity:I->bool) (k:K ring) (d:real) <=>
    !(L:beal_series) (A:idx->bool) (B:idx->idx->K) h w len r c
     (t:real) (H:real) (R:real) E (f:idx->idx->K).
        beal_pc_series L /\ ~beal_countable_inter_filter (FST L) /\
        FINITE A /\
        (!a b. a IN A /\ b IN A
               ==> B a b IN ring_carrier (ring_of_integers k)) /\
        beal_stap_residual k A B h w len r /\
        beal_cone_sector_hi (beal_cut_i c) -
        beal_cone_sector_lo (beal_cut_i c) <= &2 /\
        &0 <= t /\ t <= H /\
        (!a. a IN A ==> t <= h a /\ h a <= H) /\
        d <= R /\
        (!a. a IN A ==> &0 <= w a /\ w a <= R) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        (!a x. a IN A /\ x IN beal_cone_env_carrier E
               ==> f a x IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> beal_cone_env_typed E (beal_cut_i c) (f a)) /\
        (!sg a x. sg IN complex_embeddings k /\ a IN A /\
                  x IN beal_cone_env_carrier E
                  ==> norm(sg (f a x)) <= exp(w a + d))
        ==> beal_pc_read_bound L (\i. E)
              (beal_pc_read_fsup L (\i. E) A
                 (\a. beal_pc_read_tap_mod L k E c (h a) 0
                        (\x. ring_sum k A
                               (\b. ring_mul k (B a b) (f b x)))))
              (beal_pc_read_fsup L (\i. E) A
                 (\a. beal_pc_read_tap_mod L k E c t 0 (f a)))
              (\i. beal_cone_sector_mass (beal_cut_j c) *
                   sum A (\a. (h a - t) *
                              (sum (complex_embeddings k) (\sg. len sg a) +
                               d pow 2)) +
                   &(CARD A) * (d * H * R * exp(--d / &4)))`;;

type_invention_error := false;;
