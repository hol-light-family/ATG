(* ========================================================================= *)
(* The letters of the graph rows, actions on a single tensor factor (a       *)
(* matrix over the integers of the field and a vector of depth increments),  *)
(* the certificate of Gram-Schmidt lengths of an action, and the cipher      *)
(* matrices and the pure and mixed actions of an input of the spectral       *)
(* inequality.                                                               *)
(*                                                                           *)
(* The constants (prefix beal_cal_).                                         *)
(*   beal_cal_x_coord m, beal_cal_coord m, beal_cal_letter m                 *)
(*                                 the index sets (sets of idx)              *)
(*   :beal_cal_act = (idx->idx->K)#(idx->real)                               *)
(*                                 an action, the pair (mat,h); validity     *)
(*                                 beal_cal_act k m a                        *)
(*   beal_cal_act_mat a, beal_cal_act_h a                                    *)
(*                                 the two components of an action           *)
(*   beal_cal_act_log_scale w      the column log-scale                      *)
(*   :beal_cal_act_vol             a certificate, the triple                 *)
(*                                 (len,lo,rank); validity                   *)
(*                                 beal_cal_act_vol k m a w V                *)
(*   beal_cal_act_vol_len V, _vol_lo V, _vol_rank V                          *)
(*                                 the three components of a certificate     *)
(*   beal_cal_act_vol_pred k m a V the sum over the letters i of h i times   *)
(*                                 the sum over the embeddings sg of         *)
(*                                 len sg i                                  *)
(*   beal_cal_act_idle k           the idle action                           *)
(*   beal_cal_act_x_only k M h     the action with M on the X letters        *)
(*   beal_cal_cipher k s           the cipher matrix                         *)
(*   beal_cal_cipher_flag k s v    the cipher matrix with the flag basis     *)
(*   beal_cal_pure_h U t           depth increments, uniform flag depth      *)
(*   beal_cal_flag_h s U t v       depth increments with flag variation      *)
(*   beal_cal_act_pure k s U t     the pure action                           *)
(*   beal_cal_act_mix k s U t v    the mixed action                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - THE FIELD. Actions, certificates, beal_cal_act_idle and                 *)
(*   beal_cal_act_x_only are stated for k:K ring over the type variable K    *)
(*   (as in Beal/beal_packet.ml), integers ring_of_integers k. Everything    *)
(*   that depends on an input s (beal_cal_cipher, beal_cal_cipher_flag,      *)
(*   beal_cal_flag_h, beal_cal_act_pure, beal_cal_act_mix, and all of        *)
(*   Beal/beal_calibration_state.ml) is at the type complex:                 *)
(*   k:complex ring with beal_spectral_field k and s:beal_input with         *)
(*   beal_spectral_input k emb s (Beal/beal_spectral.ml). The type           *)
(*   abbreviations beal_cal_act and beal_cal_act_vol contain the type        *)
(*   variable K, so in a statement at the type complex an action is NOT      *)
(*   annotated with the abbreviation: its type is inferred from              *)
(*   k:complex ring or from s.                                               *)
(* - Index sets: beal_cal_x_coord m is ixsum (ixnums m) (ixnums 2), which    *)
(*   for m = beal_spectral_input_m s is the set beal_spectral_input_rows s   *)
(*   of Beal/beal_spectral.ml (BEAL_CAL_X_COORD_ROWS); beal_cal_coord m is   *)
(*   ixsum (beal_cal_x_coord m) (ixnums 2); beal_cal_letter m is             *)
(*   ixsum (beal_cal_coord m) (beal_cal_coord m). The two parts of an ixsum  *)
(*   are reached by ixinl, ixinr, a function given on the two parts is       *)
(*   ixcase f g, and the two elements of ixnums 2 are the codes Ixn 0 and    *)
(*   Ixn 1.                                                                  *)
(* - Matrices over the integers are functions idx->idx->K on the index sets, *)
(*   not normalized, with entries in ring_carrier (ring_of_integers k) on    *)
(*   the index sets by the validity predicates; arithmetic is that of the    *)
(*   ring ring_of_integers k (written O below), as in Beal/beal_packet.ml.   *)
(*   The unit and zero matrices are written out; a matrix of four blocks is  *)
(*   beal_cal_mat_from_blocks and the value of a pair at a code of ixnums 2  *)
(*   is beal_cal_mat_vec2 (Beal/beal_calibration_support_matrix.ml).         *)
(* - An action is the PAIR (mat,h) with the validity predicate               *)
(*   beal_cal_act k m a (the entries of mat on the letters are integers of   *)
(*   k). A certificate for an action a and a real w is the TRIPLE            *)
(*   V = (len,lo,rank) with beal_cal_act_vol k m a w V, the conjunction of   *)
(*   four conditions. The embeddings sg are the elements of                  *)
(*   complex_embeddings k; the product of the matrix lo sg and the image of  *)
(*   mat under sg is written out with vsum over the letters.                 *)
(* - The matrix L of an input s on its rows is beal_spectral_input_l_ix s    *)
(*   (rows as pairs, the two padding rows zero); the integer matrix of the   *)
(*   flag of s at v is the pair of the rows beal_spectral_flag_alpha,        *)
(*   beal_spectral_flag_beta, cast into O by ring_of_int O.                  *)
(* - beal_cal_pure_h and beal_cal_act_log_scale do not take s or m;          *)
(*   beal_cal_act_idle and beal_cal_act_x_only take k (the ring of the       *)
(*   entries).                                                               *)
(* The theorems: the index sets (BEAL_CAL_X_COORD_FINITE, _COORD_FINITE,     *)
(* _LETTER_FINITE, _X_COORD_ROWS, _IN_X_COORD, _IN_COORD, _IN_LETTER,        *)
(* _FORALL_IN_COORD, _FORALL_IN_LETTER); actions and certificates            *)
(* (BEAL_CAL_ACT_CLAUSES, _ACT_MAT_INTEGER, BEAL_CAL_ACT_VOL_CLAUSES); the   *)
(* unfoldings BEAL_CAL_ACT_LOG_SCALE, _ACT_IDLE_CLAUSES,                     *)
(* _ACT_X_ONLY_CLAUSES, _CIPHER_CLAUSES, _CIPHER_FLAG_CLAUSES, _PURE_H,      *)
(* _FLAG_H, _ACT_PURE_CLAUSES, _ACT_MIX_CLAUSES; the validity of every       *)
(* operation (BEAL_CAL_ACT_IDLE, _ACT_X_ONLY, _CIPHER, _CIPHER_FLAG,         *)
(* _ACT_PURE, _ACT_MIX).                                                     *)
(* Inputs: Beal/beal_spectral.ml (the input s, the rows, the flags);         *)
(* Beal/beal_calibration_support_matrix.ml (block matrices).                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral.ml";;
needs "Beal/beal_calibration_support_matrix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Positions for graph rows (the two extra rows of L are zero).              *)
(* ------------------------------------------------------------------------- *)

let beal_cal_x_coord = new_definition
 `beal_cal_x_coord (m:num) = ixsum (ixnums m) (ixnums 2)`;;

let beal_cal_coord = new_definition
 `beal_cal_coord (m:num) = ixsum (beal_cal_x_coord m) (ixnums 2)`;;

let beal_cal_letter = new_definition
 `beal_cal_letter (m:num) = ixsum (beal_cal_coord m) (beal_cal_coord m)`;;

(* beal_cal_x_coord m is finite, with m + 2 elements *)
let BEAL_CAL_X_COORD_FINITE = prove
 (`!m:num. FINITE (beal_cal_x_coord m) /\ CARD (beal_cal_x_coord m) = m + 2`,
  SIMP_TAC[beal_cal_x_coord; TR_BASIC_FINITE_IXSUM; TR_BASIC_CARD_IXSUM;
           TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS]);;

(* beal_cal_coord m is finite, with m + 4 elements *)
let BEAL_CAL_COORD_FINITE = prove
 (`!m:num. FINITE (beal_cal_coord m) /\ CARD (beal_cal_coord m) = m + 4`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_FINITE_IXSUM; TR_BASIC_CARD_IXSUM;
    TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; BEAL_CAL_X_COORD_FINITE]);;

(* beal_cal_letter m is finite, with 2 m + 8 elements *)
let BEAL_CAL_LETTER_FINITE = prove
 (`!m:num. FINITE (beal_cal_letter m) /\
           CARD (beal_cal_letter m) = 2 * m + 8`,
  ASM_SMT_TAC[beal_cal_letter; TR_BASIC_FINITE_IXSUM; TR_BASIC_CARD_IXSUM;
    BEAL_CAL_COORD_FINITE]);;

(* beal_cal_x_coord (beal_spectral_input_m s) is the set of the rows of s *)
let BEAL_CAL_X_COORD_ROWS = prove
 (`!s. beal_cal_x_coord (beal_spectral_input_m s) =
       beal_spectral_input_rows s`,
  REWRITE_TAC[beal_cal_x_coord; beal_spectral_input_rows]);;

(* The elements of beal_cal_x_coord m *)
let BEAL_CAL_IN_X_COORD = prove
 (`(!(m:num) i. ixinl i IN beal_cal_x_coord m <=> i IN ixnums m) /\
   (!(m:num) i. ixinr i IN beal_cal_x_coord m <=> i IN ixnums 2)`,
  REWRITE_TAC[beal_cal_x_coord; TR_BASIC_IXINL_IN_IXSUM]);;

(* The elements of beal_cal_coord m *)
let BEAL_CAL_IN_COORD = prove
 (`(!(m:num) i. ixinl i IN beal_cal_coord m <=> i IN beal_cal_x_coord m) /\
   (!(m:num) i. ixinr i IN beal_cal_coord m <=> i IN ixnums 2)`,
  REWRITE_TAC[beal_cal_coord; TR_BASIC_IXINL_IN_IXSUM]);;

(* The elements of beal_cal_letter m *)
let BEAL_CAL_IN_LETTER = prove
 (`(!(m:num) i. ixinl i IN beal_cal_letter m <=> i IN beal_cal_coord m) /\
   (!(m:num) i. ixinr i IN beal_cal_letter m <=> i IN beal_cal_coord m)`,
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IXINL_IN_IXSUM]);;

(* Quantification over beal_cal_coord m, by the two parts of the sum *)
let BEAL_CAL_FORALL_IN_COORD = prove
 (`!(m:num) (p:idx->bool).
        (!i. i IN beal_cal_coord m ==> p i) <=>
        (!i. i IN beal_cal_x_coord m ==> p (ixinl i)) /\
        (!i. i IN ixnums 2 ==> p (ixinr i))`,
  REWRITE_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

(* Quantification over beal_cal_letter m, by the two parts of the sum *)
let BEAL_CAL_FORALL_IN_LETTER = prove
 (`!(m:num) (p:idx->bool).
        (!i. i IN beal_cal_letter m ==> p i) <=>
        (!i. i IN beal_cal_coord m ==> p (ixinl i)) /\
        (!i. i IN beal_cal_coord m ==> p (ixinr i))`,
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An action on a single factor: the pair (mat,h).                           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_cal_act",`:(idx->idx->K)#(idx->real)`);;

let beal_cal_act_mat = new_definition
 `beal_cal_act_mat (a:beal_cal_act) = FST a`;;

let beal_cal_act_h = new_definition
 `beal_cal_act_h (a:beal_cal_act) = SND a`;;

(* The validity of an action: the entries of mat on the letters are          *)
(* integers of k                                                             *)
let beal_cal_act = new_definition
 `beal_cal_act (k:K ring) (m:num) (a:beal_cal_act) <=>
    !i j. i IN beal_cal_letter m /\ j IN beal_cal_letter m
          ==> beal_cal_act_mat a i j IN ring_carrier (ring_of_integers k)`;;

(* The components of an explicit action *)
let BEAL_CAL_ACT_CLAUSES = prove
 (`!(M:idx->idx->K) h.
        beal_cal_act_mat (M,h) = M /\ beal_cal_act_h (M,h) = h`,
  REWRITE_TAC[beal_cal_act_mat; beal_cal_act_h]);;

(* The entries of the matrix of a valid action are integers of k *)
let BEAL_CAL_ACT_MAT_INTEGER = prove
 (`!(k:K ring) (m:num) a i j.
        beal_cal_act k m a /\
        i IN beal_cal_letter m /\ j IN beal_cal_letter m
        ==> beal_cal_act_mat a i j IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_act]);;

(* ------------------------------------------------------------------------- *)
(* The column log-scale, the volume certificate, the idle action and the     *)
(* actions on the X letters.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The column log-scale: Z letters are shorter than X letters (w = -2 log D) *)
let beal_cal_act_log_scale = new_definition
 `beal_cal_act_log_scale (w:real) = ixcase (\i:idx. &0) (\i:idx. w)`;;

(* The values of beal_cal_act_log_scale *)
let BEAL_CAL_ACT_LOG_SCALE = prove
 (`(!w i. beal_cal_act_log_scale w (ixinl i) = &0) /\
   (!w i. beal_cal_act_log_scale w (ixinr i) = w)`,
  REWRITE_TAC[beal_cal_act_log_scale; TR_BASIC_IXCASE]);;

(* The certificate for the Gram-Schmidt lengths of the rows after column     *)
(* scaling; the data (len,lo,rank)                                           *)
new_type_abbrev("beal_cal_act_vol",
 `:((K->complex)->idx->real)#((K->complex)->idx->idx->complex)#(idx->num)`);;

let beal_cal_act_vol_len = new_definition
 `beal_cal_act_vol_len (V:beal_cal_act_vol) = FST V`;;

let beal_cal_act_vol_lo = new_definition
 `beal_cal_act_vol_lo (V:beal_cal_act_vol) = FST(SND V)`;;

let beal_cal_act_vol_rank = new_definition
 `beal_cal_act_vol_rank (V:beal_cal_act_vol) = SND(SND V)`;;

(* The validity of a certificate: four conditions *)
let beal_cal_act_vol = new_definition
 `beal_cal_act_vol (k:K ring) (m:num) (a:beal_cal_act) (w:real)
                   (V:beal_cal_act_vol) <=>
    (!sg i. sg IN complex_embeddings k /\ i IN beal_cal_letter m
            ==> beal_cal_act_vol_lo V sg i i = Cx(&1)) /\
    (!sg i j. sg IN complex_embeddings k /\
              i IN beal_cal_letter m /\ j IN beal_cal_letter m /\
              ~(beal_cal_act_vol_lo V sg i j = Cx(&0))
              ==> i = j \/
                  beal_cal_act_vol_rank V j < beal_cal_act_vol_rank V i /\
                  beal_cal_act_h a i <= beal_cal_act_h a j) /\
    (!sg i. sg IN complex_embeddings k /\ i IN beal_cal_letter m
            ==> sum (beal_cal_letter m)
                    (\j. norm(vsum (beal_cal_letter m)
                                (\l. beal_cal_act_vol_lo V sg i l *
                                     sg (beal_cal_act_mat a l j))) pow 2 *
                         exp(&2 * beal_cal_act_log_scale w j)) <=
                exp(&2 * beal_cal_act_vol_len V sg i)) /\
    (!sg. sg IN complex_embeddings k
          ==> sum (beal_cal_letter m) (\i. beal_cal_act_vol_len V sg i) =
              sum (beal_cal_letter m) (\j. beal_cal_act_log_scale w j))`;;

(* The components of an explicit certificate *)
let BEAL_CAL_ACT_VOL_CLAUSES = prove
 (`!(len:(K->complex)->idx->real) lo rk.
        beal_cal_act_vol_len (len,lo,rk) = len /\
        beal_cal_act_vol_lo (len,lo,rk) = lo /\
        beal_cal_act_vol_rank (len,lo,rk) = rk`,
  REWRITE_TAC[beal_cal_act_vol_len; beal_cal_act_vol_lo;
              beal_cal_act_vol_rank]);;

let beal_cal_act_vol_pred = new_definition
 `beal_cal_act_vol_pred (k:K ring) (m:num) (a:beal_cal_act)
                        (V:beal_cal_act_vol) =
    sum (beal_cal_letter m)
        (\i. beal_cal_act_h a i *
             sum (complex_embeddings k) (\sg. beal_cal_act_vol_len V sg i))`;;

(* The idle action: the unit matrix, no depth increment *)
let beal_cal_act_idle = new_definition
 `beal_cal_act_idle (k:K ring) =
    ((\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                        else ring_0 (ring_of_integers k)),
     (\i:idx. &0))`;;

(* An action on the X letters: the matrix M on the X letters, the identity   *)
(* on the Z letters                                                          *)
let beal_cal_act_x_only = new_definition
 `beal_cal_act_x_only (k:K ring) (M:idx->idx->K) (h:idx->real) =
    (beal_cal_mat_from_blocks M
       (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
       (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
       (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                          else ring_0 (ring_of_integers k)),
     ixcase h (\i:idx. &0))`;;

(* The components of beal_cal_act_idle k *)
let BEAL_CAL_ACT_IDLE_CLAUSES = prove
 (`!k:K ring.
        beal_cal_act_mat (beal_cal_act_idle k) =
        (\i j. if i = j then ring_1 (ring_of_integers k)
               else ring_0 (ring_of_integers k)) /\
        beal_cal_act_h (beal_cal_act_idle k) = (\i. &0)`,
  REWRITE_TAC[beal_cal_act_idle; BEAL_CAL_ACT_CLAUSES]);;

(* The components of beal_cal_act_x_only k M h *)
let BEAL_CAL_ACT_X_ONLY_CLAUSES = prove
 (`!(k:K ring) M h.
        beal_cal_act_mat (beal_cal_act_x_only k M h) =
        beal_cal_mat_from_blocks M
          (\i j. ring_0 (ring_of_integers k))
          (\i j. ring_0 (ring_of_integers k))
          (\i j. if i = j then ring_1 (ring_of_integers k)
                 else ring_0 (ring_of_integers k)) /\
        beal_cal_act_h (beal_cal_act_x_only k M h) = ixcase h (\i. &0)`,
  REWRITE_TAC[beal_cal_act_x_only; BEAL_CAL_ACT_CLAUSES]);;

(* beal_cal_act_idle k is a valid action *)
let BEAL_CAL_ACT_IDLE = prove
 (`!(k:K ring) (m:num). beal_cal_act k m (beal_cal_act_idle k)`,
  ASM_SMT_TAC[beal_cal_act; BEAL_CAL_ACT_IDLE_CLAUSES; RING_0; RING_1]);;

(* beal_cal_act_x_only k M h is a valid action if M has integer entries *)
let BEAL_CAL_ACT_X_ONLY = prove
 (`!(k:K ring) (m:num) M h.
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m
               ==> M i j IN ring_carrier (ring_of_integers k))
        ==> beal_cal_act k m (beal_cal_act_x_only k M h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_act; BEAL_CAL_ACT_X_ONLY_CLAUSES; beal_cal_letter;
              TR_BASIC_IN_IXSUM] THEN
  ASM_SMT_TAC[BEAL_CAL_MAT_FROM_BLOCKS; RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The cipher matrices of an input s of the spectral inequality, the depth   *)
(* increments, and the pure and mixed actions.                               *)
(* ------------------------------------------------------------------------- *)

(* The cipher change of basis; the last two rows are y *)
let beal_cal_cipher = new_definition
 `beal_cal_cipher (k:complex ring) (s:beal_input) =
    beal_cal_mat_from_blocks
      (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k))
      (\i j. ring_neg (ring_of_integers k)
               (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j))
      (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
      (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k))`;;

(* As beal_cal_cipher, incorporating the flag basis *)
let beal_cal_cipher_flag = new_definition
 `beal_cal_cipher_flag (k:complex ring) (s:beal_input) (v:complex->bool) =
    beal_cal_mat_from_blocks
      (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                         else ring_0 (ring_of_integers k))
      (\i j. ring_neg (ring_of_integers k)
               (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j))
      (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
      (\i j. ring_of_int (ring_of_integers k)
               (beal_cal_mat_vec2
                  (beal_cal_mat_vec2
                     (beal_spectral_flag_alpha (beal_spectral_input_flag s v),
                      beal_spectral_flag_beta (beal_spectral_input_flag s v))
                     i) j))`;;

(* Depth increments at a uniform flag depth *)
let beal_cal_pure_h = new_definition
 `beal_cal_pure_h (U:real) (t:real) = ixcase (\i:idx. U) (\i:idx. t)`;;

(* Depth increments with flag variation *)
let beal_cal_flag_h = new_definition
 `beal_cal_flag_h (s:beal_input) (U:real) (t:real) (v:complex->bool) =
    ixcase (\i:idx. U)
           (beal_cal_mat_vec2
              (t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2,
               t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2))`;;

(* The pure action *)
let beal_cal_act_pure = new_definition
 `beal_cal_act_pure (k:complex ring) (s:beal_input) (U:real) (t:real) =
    beal_cal_act_x_only k (beal_cal_cipher k s) (beal_cal_pure_h U t)`;;

(* The mixed action *)
let beal_cal_act_mix = new_definition
 `beal_cal_act_mix (k:complex ring) (s:beal_input) (U:real) (t:real)
                   (v:complex->bool) =
    (beal_cal_mat_from_blocks
       (beal_cal_cipher_flag k s v) (beal_cal_cipher_flag k s v)
       (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
       (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                          else ring_0 (ring_of_integers k)),
     ixcase (beal_cal_flag_h s U t v) (\i:idx. &0))`;;

(* The entries of beal_cal_cipher k s by blocks *)
let BEAL_CAL_CIPHER_CLAUSES = prove
 (`(!k s i j. beal_cal_cipher k s (ixinl i) (ixinl j) =
              if i = j then ring_1 (ring_of_integers k)
              else ring_0 (ring_of_integers k)) /\
   (!k s i j. beal_cal_cipher k s (ixinl i) (ixinr j) =
              ring_neg (ring_of_integers k)
                (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)) /\
   (!k s i j. beal_cal_cipher k s (ixinr i) (ixinl j) =
              ring_0 (ring_of_integers k)) /\
   (!k s i j. beal_cal_cipher k s (ixinr i) (ixinr j) =
              if i = j then ring_1 (ring_of_integers k)
              else ring_0 (ring_of_integers k))`,
  REWRITE_TAC[beal_cal_cipher; BEAL_CAL_MAT_FROM_BLOCKS]);;

(* The entries of beal_cal_cipher_flag k s v by blocks *)
let BEAL_CAL_CIPHER_FLAG_CLAUSES = prove
 (`(!k s v i j. beal_cal_cipher_flag k s v (ixinl i) (ixinl j) =
                if i = j then ring_1 (ring_of_integers k)
                else ring_0 (ring_of_integers k)) /\
   (!k s v i j. beal_cal_cipher_flag k s v (ixinl i) (ixinr j) =
                ring_neg (ring_of_integers k)
                  (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)) /\
   (!k s v i j. beal_cal_cipher_flag k s v (ixinr i) (ixinl j) =
                ring_0 (ring_of_integers k)) /\
   (!k s v i j.
        beal_cal_cipher_flag k s v (ixinr i) (ixinr j) =
        ring_of_int (ring_of_integers k)
          (beal_cal_mat_vec2
             (beal_cal_mat_vec2
                (beal_spectral_flag_alpha (beal_spectral_input_flag s v),
                 beal_spectral_flag_beta (beal_spectral_input_flag s v))
                i) j))`,
  REWRITE_TAC[beal_cal_cipher_flag; BEAL_CAL_MAT_FROM_BLOCKS]);;

(* The values of beal_cal_pure_h *)
let BEAL_CAL_PURE_H = prove
 (`(!U t i. beal_cal_pure_h U t (ixinl i) = U) /\
   (!U t i. beal_cal_pure_h U t (ixinr i) = t)`,
  REWRITE_TAC[beal_cal_pure_h; TR_BASIC_IXCASE]);;

(* The values of beal_cal_flag_h *)
let BEAL_CAL_FLAG_H = prove
 (`(!s U t v i. beal_cal_flag_h s U t v (ixinl i) = U) /\
   (!s U t v.
        beal_cal_flag_h s U t v (ixinr (Ixn 0)) =
        t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2) /\
   (!s U t v.
        beal_cal_flag_h s U t v (ixinr (Ixn 1)) =
        t - beal_spectral_flag_w (beal_spectral_input_flag s v) / &2)`,
  REWRITE_TAC[beal_cal_flag_h; TR_BASIC_IXCASE; BEAL_CAL_MAT_VEC2]);;

(* The components of beal_cal_act_pure k s U t *)
let BEAL_CAL_ACT_PURE_CLAUSES = prove
 (`!k s U t.
        beal_cal_act_mat (beal_cal_act_pure k s U t) =
        beal_cal_mat_from_blocks (beal_cal_cipher k s)
          (\i j. ring_0 (ring_of_integers k))
          (\i j. ring_0 (ring_of_integers k))
          (\i j. if i = j then ring_1 (ring_of_integers k)
                 else ring_0 (ring_of_integers k)) /\
        beal_cal_act_h (beal_cal_act_pure k s U t) =
        ixcase (beal_cal_pure_h U t) (\i. &0)`,
  REWRITE_TAC[beal_cal_act_pure; BEAL_CAL_ACT_X_ONLY_CLAUSES]);;

(* The components of beal_cal_act_mix k s U t v *)
let BEAL_CAL_ACT_MIX_CLAUSES = prove
 (`!k s U t v.
        beal_cal_act_mat (beal_cal_act_mix k s U t v) =
        beal_cal_mat_from_blocks
          (beal_cal_cipher_flag k s v) (beal_cal_cipher_flag k s v)
          (\i j. ring_0 (ring_of_integers k))
          (\i j. if i = j then ring_1 (ring_of_integers k)
                 else ring_0 (ring_of_integers k)) /\
        beal_cal_act_h (beal_cal_act_mix k s U t v) =
        ixcase (beal_cal_flag_h s U t v) (\i. &0)`,
  REWRITE_TAC[beal_cal_act_mix; BEAL_CAL_ACT_CLAUSES]);;

(* The entries of beal_cal_cipher k s are integers of k *)
let BEAL_CAL_CIPHER = prove
 (`!k emb s i j.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        i IN beal_cal_coord (beal_spectral_input_m s) /\
        j IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_cipher k s i j IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; BEAL_CAL_X_COORD_ROWS;
    BEAL_CAL_CIPHER_CLAUSES; RING_0; RING_1; RING_NEG; beal_cal_mat_vec2;
    BEAL_SPECTRAL_INPUT_L_IX_INT]);;

(* The entries of beal_cal_cipher_flag k s v are integers of k *)
let BEAL_CAL_CIPHER_FLAG = prove
 (`!k emb s v i j.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        i IN beal_cal_coord (beal_spectral_input_m s) /\
        j IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_cipher_flag k s v i j IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; BEAL_CAL_X_COORD_ROWS;
    BEAL_CAL_CIPHER_FLAG_CLAUSES; RING_0; RING_1; RING_OF_INT; RING_NEG;
    beal_cal_mat_vec2; BEAL_SPECTRAL_INPUT_L_IX_INT]);;

(* beal_cal_act_pure k s U t is a valid action *)
let BEAL_CAL_ACT_PURE = prove
 (`!k emb s U t.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> beal_cal_act k (beal_spectral_input_m s)
                         (beal_cal_act_pure k s U t)`,
  ASM_SMT_TAC[beal_cal_act_pure; BEAL_CAL_ACT_X_ONLY; BEAL_CAL_CIPHER]);;

(* beal_cal_act_mix k s U t v is a valid action *)
let BEAL_CAL_ACT_MIX = prove
 (`!k emb s U t v.
        beal_spectral_field k /\ beal_spectral_input k emb s
        ==> beal_cal_act k (beal_spectral_input_m s)
                         (beal_cal_act_mix k s U t v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_act; BEAL_CAL_ACT_MIX_CLAUSES; beal_cal_letter;
              TR_BASIC_IN_IXSUM] THEN
  ASM_SMT_TAC[BEAL_CAL_MAT_FROM_BLOCKS; RING_0; RING_1; BEAL_CAL_CIPHER_FLAG]);;

type_invention_error := false;;
