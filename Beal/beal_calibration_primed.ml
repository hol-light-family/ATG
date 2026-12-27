(* ========================================================================= *)
(* The cipher and flag forms of an input, the vector of primed outputs of a  *)
(* state (the outputs of the packet after the priming basis), its X and Z    *)
(* halves, the responses of an action, the single taps                       *)
(* (beal_cal_state_ask), and the expansion of the tap tests of a state as    *)
(* sums of single taps (BEAL_CAL_STATE_PACKET_TAPS_EQ, _TAPS_EQ,             *)
(* _RESERVE_EQ).                                                             *)
(*                                                                           *)
(*   beal_cal_cipher_val k s x i       the cipher form of the vector x       *)
(*   beal_cal_flag_val k s v x i       the flag form of x at the place v     *)
(*   beal_cal_state_primed k s q A st j n x i                                *)
(*                                     the vector of primed outputs          *)
(*   beal_cal_state_x, beal_cal_state_z (the same arguments)                 *)
(*                                     its X and Z halves                    *)
(*   beal_cal_state_resp k s q A st a j n x                                  *)
(*                                     the responses of the action a: the    *)
(*                                     primed outputs in the move basis      *)
(*   beal_cal_state_ask s A st f h m   a single tap on the signal f          *)
(*                                                                           *)
(* Encoding (see Beal/beal_calibration_state.ml and                          *)
(* Beal/beal_calibration_move.ml).                                           *)
(* - THE ROW INDEX is the pair of ARGUMENTS (j:idx) (n:num): j is an element *)
(*   of A, n is the batch coordinate (n < q, a number as in                  *)
(*   Beal/beal_packet.ml). A sum over the row index is the iterated sum over *)
(*   A and {n | n < q}; for all row indices is !j n. j IN A /\ n < q ==> ... *)
(*   Where the row indices are needed as an index SET of idx codes (the      *)
(*   signals of Beal/beal_spectral_bound_test.ml), it is ixprod A (ixnums q) *)
(*   and the function is \c. f (ixfst c) (@n. ixsnd c = Ixn n).              *)
(* - An assignment of the packet of the state is a code x IN                 *)
(*   beal_packet_assign (beal_cal_state_ix s A) (beal_cal_state_p st); a     *)
(*   signal on the assignments is f:idx->complex.                            *)
(* - Arithmetic of the integers of k is that of the ring ring_of_integers k  *)
(*   (written O), as in Beal/beal_packet.ml: beal_cal_state_primed, _x, _z   *)
(*   and the components of beal_cal_state_resp on the letters are integers   *)
(*   for ALL arguments. A matrix M applied to a vector x is                  *)
(*   rmatrix_apply O X X M x (Library/rmatrix.ml; it is normalized outside   *)
(*   X), so an equation between vectors is stated at each index of the       *)
(*   index set.                                                              *)
(* - beal_cal_cipher_val and beal_cal_flag_val are for vectors with values   *)
(*   in the integers of k (x:idx->complex); for vectors of functions         *)
(*   (Beal/beal_spectral_bound_local.ml) they are applied pointwise. Their   *)
(*   sums of two terms are ring_sum O (ixnums 2); the multiplication by an   *)
(*   integer is multiplication by ring_of_int O.                             *)
(* - A sum of tests is beal_wp_test_sum k E J f; the argument m of           *)
(*   beal_cal_state_ask is always written (0 in BEAL_CAL_STATE_TAPS_EQ).     *)
(* - Statements that hold for all arguments are stated without the typing    *)
(*   of those arguments, with the reason in a comment: beal_packet_out is an *)
(*   integer for all arguments, so no statement needs n < q or x IN          *)
(*   beal_packet_assign (..).                                                *)
(* - BEAL_CAL_STATE_SUM_J_CONST needs FINITE A only (not ~(A = {})).         *)
(* The typing of the definitions: BEAL_CAL_CIPHER_VAL, _FLAG_VAL,            *)
(* BEAL_CAL_STATE_PRIMED, _X, _Z, _RESP, _ASK.                               *)
(* Inputs: Beal/beal_calibration_state_bounds.ml (and through it the state,  *)
(* the packet laws).                                                         *)
(* The proofs also use RMATRIX_APPLY_COMPONENT, RING_SUM,                    *)
(* TR_TENSOR_LAYOUT_RING_SUM_IXPROD (a ring sum over ixprod),                *)
(* BEAL_CAL_MAT_FROM_BLOCKS, BEAL_CAL_MAT_KRON, BEAL_WP_TEST_SUM_EQ,         *)
(* BEAL_WP_TEST_SUM_APPLY, BEAL_PACKET_OUT, BEAL_PACKET_TAP_MK, and          *)
(* BEAL_CAL_TEST_SUM_IXPROD of Beal/beal_calibration_state_identities.ml     *)
(* (in the proof of BEAL_CAL_STATE_PACKET_TAPS_EQ).                          *)
(* Lemmas of the proofs: BEAL_CAL_RING_SUM_ZERO_ROW,                         *)
(* BEAL_CAL_MAT_FROM_BLOCKS_APPLY (a block matrix applied to a vector, at    *)
(* each index), BEAL_CAL_L_VEC2_INTEGER, BEAL_CAL_TEST_SUM_SWAP; and         *)
(* BEAL_CAL_RING_SUM_IXSUM, BEAL_CAL_RING_SUM_UNIT_ROW of                    *)
(* Beal/beal_calibration_support_matrix.ml.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_state_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cipher and flag forms of a vector on the coordinates.                 *)
(* ------------------------------------------------------------------------- *)

(* The cipher form of x at i (i IN beal_cal_x_coord (..)) *)
let beal_cal_cipher_val = new_definition
 `beal_cal_cipher_val (k:complex ring) (s:beal_input) (x:idx->complex)
                      (i:idx) =
    ring_sub (ring_of_integers k) (x (ixinl i))
      (ring_sum (ring_of_integers k) (ixnums 2)
         (\j. ring_mul (ring_of_integers k)
                (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)
                (x (ixinr j))))`;;

(* The flag form of x at i (i IN ixnums 2) *)
let beal_cal_flag_val = new_definition
 `beal_cal_flag_val (k:complex ring) (s:beal_input) (v:complex->bool)
                    (x:idx->complex) (i:idx) =
    ring_sum (ring_of_integers k) (ixnums 2)
      (\j. ring_mul (ring_of_integers k)
             (ring_of_int (ring_of_integers k)
                (beal_cal_mat_vec2
                   (beal_cal_mat_vec2
                      (beal_spectral_flag_alpha (beal_spectral_input_flag s v),
                       beal_spectral_flag_beta (beal_spectral_input_flag s v))
                      i) j))
             (x (ixinr j)))`;;

(* The cipher form is an integer of k for an integral vector *)
let BEAL_CAL_CIPHER_VAL = prove
 (`!k s x i.
        x (ixinl i) IN ring_carrier (ring_of_integers k)
        ==> beal_cal_cipher_val k s x i IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_cipher_val; RING_SUB; RING_SUM]);;

(* The flag form is an integer of k, for all arguments *)
let BEAL_CAL_FLAG_VAL = prove
 (`!k s v x i.
        beal_cal_flag_val k s v x i IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_cal_flag_val; RING_SUM]);;

(* A zero row against an integral vector *)
let BEAL_CAL_RING_SUM_ZERO_ROW = prove
 (`!(r:R ring) X (v:idx->R).
        (!j. j IN X ==> v j IN ring_carrier r)
        ==> ring_sum r X (\j. ring_mul r (ring_0 r) (v j)) = ring_0 r`,
  ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO; RING_SUM_0]);;

(* A block matrix applied to a vector, at each index *)
let BEAL_CAL_MAT_FROM_BLOCKS_APPLY = prove
 (`!(r:R ring) X Y a b c d (v:idx->R).
        FINITE X /\ FINITE Y
        ==> (!i. i IN X
                 ==> rmatrix_apply r (ixsum X Y) (ixsum X Y)
                       (beal_cal_mat_from_blocks a b c d) v (ixinl i) =
                     ring_add r
                       (ring_sum r X (\j. ring_mul r (a i j) (v (ixinl j))))
                       (ring_sum r Y (\j. ring_mul r (b i j) (v (ixinr j))))) /\
            (!i. i IN Y
                 ==> rmatrix_apply r (ixsum X Y) (ixsum X Y)
                       (beal_cal_mat_from_blocks a b c d) v (ixinr i) =
                     ring_add r
                       (ring_sum r X (\j. ring_mul r (c i j) (v (ixinl j))))
                       (ring_sum r Y (\j. ring_mul r (d i j) (v (ixinr j)))))`,
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; TR_BASIC_IXINL_IN_IXSUM;
    BEAL_CAL_RING_SUM_IXSUM; BEAL_CAL_MAT_FROM_BLOCKS]);;

(* The entries of the rows beal_spectral_input_l_ix s i are integers *)
let BEAL_CAL_L_VEC2_INTEGER = prove
 (`!k emb s i j.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        i IN beal_cal_x_coord (beal_spectral_input_m s)
        ==> beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[BEAL_SPECTRAL_INPUT_L_IX_INT; BEAL_CAL_X_COORD_ROWS;
    beal_cal_mat_vec2]);;

let BEAL_CAL_CIPHER_MUL_VEC = prove
 (`!k emb s x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        (!l. l IN beal_cal_coord (beal_spectral_input_m s)
             ==> x l IN ring_carrier (ring_of_integers k)) /\
        i IN beal_cal_coord (beal_spectral_input_m s)
        ==> rmatrix_apply (ring_of_integers k)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_cipher k s) x i =
            ixcase (beal_cal_cipher_val k s x) (\j. x (ixinr j)) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_coord] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXCASE; beal_cal_cipher;
    BEAL_CAL_MAT_FROM_BLOCKS_APPLY;
    BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS] THENL
   [ASM_SIMP_TAC[BEAL_CAL_RING_SUM_UNIT_ROW; TR_BASIC_IXINL_IN_IXSUM;
      beal_cal_cipher_val; ring_sub; RING_SUM_NEG; TR_BASIC_FINITE_IXNUMS;
      RING_MUL; BEAL_CAL_L_VEC2_INTEGER; RING_MUL_LNEG];
    ASM_SIMP_TAC[BEAL_CAL_RING_SUM_UNIT_ROW; TR_BASIC_IXINL_IN_IXSUM;
      BEAL_CAL_RING_SUM_ZERO_ROW; RING_ADD_LZERO]]);;

let BEAL_CAL_CIPHER_FLAG_MUL_VEC = prove
 (`!k emb s v x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        (!l. l IN beal_cal_coord (beal_spectral_input_m s)
             ==> x l IN ring_carrier (ring_of_integers k)) /\
        i IN beal_cal_coord (beal_spectral_input_m s)
        ==> rmatrix_apply (ring_of_integers k)
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_coord (beal_spectral_input_m s))
              (beal_cal_cipher_flag k s v) x i =
            ixcase (beal_cal_cipher_val k s x) (beal_cal_flag_val k s v x) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_coord] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXCASE; beal_cal_cipher_flag;
    BEAL_CAL_MAT_FROM_BLOCKS_APPLY;
    BEAL_CAL_X_COORD_FINITE; TR_BASIC_FINITE_IXNUMS] THENL
   [ASM_SIMP_TAC[BEAL_CAL_RING_SUM_UNIT_ROW; TR_BASIC_IXINL_IN_IXSUM;
      beal_cal_cipher_val; ring_sub; RING_SUM_NEG; TR_BASIC_FINITE_IXNUMS;
      RING_MUL; BEAL_CAL_L_VEC2_INTEGER; RING_MUL_LNEG];
    ASM_SIMP_TAC[BEAL_CAL_RING_SUM_ZERO_ROW; TR_BASIC_IXINL_IN_IXSUM;
      beal_cal_flag_val; RING_ADD_LZERO; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Primed outputs, responses, single taps.                                   *)
(* ------------------------------------------------------------------------- *)

(* The vector of primed outputs (the row index is the pair of j in A and the *)
(* batch coordinate n)                                                       *)
let beal_cal_state_primed = new_definition
 `beal_cal_state_primed (k:complex ring) (s:beal_input) (q:num)
                        (A:idx->bool) (st:beal_cal_state) (j:idx) (n:num)
                        (x:idx) (i:idx) =
    ring_sum (ring_of_integers k) A
      (\x'. ring_mul (ring_of_integers k) (beal_cal_state_mat_b st j x')
              (beal_packet_out k q (beal_cal_state_ix s A)
                 (beal_cal_state_p st) (ixpair x' i) n x))`;;

let beal_cal_state_x = new_definition
 `beal_cal_state_x (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                   (st:beal_cal_state) (j:idx) (n:num) (x:idx) (i:idx) =
    beal_cal_state_primed k s q A st j n x (ixinl i)`;;

let beal_cal_state_z = new_definition
 `beal_cal_state_z (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                   (st:beal_cal_state) (j:idx) (n:num) (x:idx) (i:idx) =
    beal_cal_state_primed k s q A st j n x (ixinr i)`;;

(* The responses: primed outputs in the move basis *)
let beal_cal_state_resp = new_definition
 `beal_cal_state_resp (k:complex ring) (s:beal_input) (q:num)
                      (A:idx->bool) (st:beal_cal_state)
                      (a:(idx->idx->complex)#(idx->real)) (j:idx) (n:num)
                      (x:idx) =
    rmatrix_apply (ring_of_integers k)
      (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_letter (beal_spectral_input_m s))
      (beal_cal_act_mat a) (beal_cal_state_primed k s q A st j n x)`;;

(* A single tap: ask for one tap on a signal in the angle, focused on the    *)
(* middle                                                                    *)
let beal_cal_state_ask = new_definition
 `beal_cal_state_ask (s:beal_input) (A:idx->bool) (st:beal_cal_state)
                     (f:idx->complex) (h:real) (m:num) =
    beal_wp_test_tap
      (beal_wp_tap_mk
         (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
         (beal_angle_cut (beal_packet_angle (beal_cal_state_p st))) f m) h`;;

(* The primed outputs are integers of k, for all arguments *)
let BEAL_CAL_STATE_PRIMED = prove
 (`!k s q A st j n x i.
        beal_cal_state_primed k s q A st j n x i IN
        ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_cal_state_primed; RING_SUM]);;

(* The X half is an integer of k *)
let BEAL_CAL_STATE_X = prove
 (`!k s q A st j n x i.
        beal_cal_state_x k s q A st j n x i IN
        ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_cal_state_x; BEAL_CAL_STATE_PRIMED]);;

(* The Z half is an integer of k *)
let BEAL_CAL_STATE_Z = prove
 (`!k s q A st j n x i.
        beal_cal_state_z k s q A st j n x i IN
        ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_cal_state_z; BEAL_CAL_STATE_PRIMED]);;

(* The responses are integers of k on the letters *)
let BEAL_CAL_STATE_RESP = prove
 (`!k s q A st a j n x i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_state_resp k s q A st a j n x i IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_state_resp; RMATRIX_APPLY_COMPONENT; RING_SUM]);;

(* A single tap is a test on the environment of the packet (f integral) *)
let BEAL_CAL_STATE_ASK = prove
 (`!k s A st f h m.
        FINITE A /\
        (!x. x IN beal_packet_assign (beal_cal_state_ix s A)
                                     (beal_cal_state_p st)
             ==> f x IN ring_carrier (ring_of_integers k))
        ==> beal_wp_test k (beal_packet_env (beal_cal_state_ix s A)
                                            (beal_cal_state_p st))
                         (beal_cal_state_ask s A st f h m)`,
  ASM_SMT_TAC[beal_cal_state_ask; BEAL_WP_TEST_TAP; BEAL_PACKET_TAP_MK;
    BEAL_CAL_STATE_IX_FINITE]);;

(* A single tap holds only taps (for all arguments) *)
let BEAL_CAL_STATE_ASK_TAPS = prove
 (`!s A st f h m. beal_wp_test_taps (beal_cal_state_ask s A st f h m)`,
  REWRITE_TAC[beal_cal_state_ask; beal_wp_test_taps; BEAL_WP_TEST_ALL_TAP]);;

(* Scaling a single tap multiplies h (for all arguments) *)
let BEAL_CAL_STATE_SCALE_ASK = prove
 (`!s A st f h m b.
        beal_wp_test_scale b (beal_cal_state_ask s A st f h m) =
        beal_cal_state_ask s A st f (b * h) m`,
  REWRITE_TAC[beal_cal_state_ask; beal_wp_test_tap; BEAL_WP_TEST_SCALE_RUN]);;

(* The rows of the packet for the Kronecker product with the matrix of an    *)
(* action are the responses. It holds for every n and x: beal_packet_out is  *)
(* an integer for all arguments (BEAL_PACKET_OUT).                           *)
let BEAL_CAL_STATE_ROW_EQ_RESP = prove
 (`!k emb s q A st a j n x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a /\
        j IN A /\ i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_packet_row k q (beal_cal_state_ix s A) (beal_cal_state_p st)
              (beal_cal_mat_kron (ring_of_integers k)
                 (beal_cal_state_mat_b st) (beal_cal_act_mat a) (ixpair j i))
              n x =
            beal_cal_state_resp k s q A st a j n x i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_packet_row; beal_cal_state_resp; beal_cal_state_ix] THEN
  ABBREV_TAC `L = beal_cal_letter (beal_spectral_input_m (s:beal_input))` THEN
  SUBGOAL_THEN `FINITE (L:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[BEAL_CAL_LETTER_FINITE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; beal_cal_state_primed;
    beal_cal_state_ix] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    lhand o snd) THEN
  ASM_SIMP_TAC[BEAL_CAL_MAT_KRON] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; BEAL_PACKET_OUT; BEAL_CAL_STATE_MAT_B_INTEGER;
      BEAL_CAL_ACT_MAT_INTEGER];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (ring_of_integers k) (L:idx->bool)
      (\l. ring_sum (ring_of_integers k) (A:idx->bool)
             (\x'. ring_mul (ring_of_integers k)
                     (beal_cal_act_mat
                        (a:(idx->idx->complex)#(idx->real)) i l)
                     (ring_mul (ring_of_integers k)
                        (beal_cal_state_mat_b st j x')
                        (beal_packet_out k q (ixprod A L)
                           (beal_cal_state_p st) (ixpair x' l) n x))))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
    ASM_SMT_TAC[RING_MUL; BEAL_PACKET_OUT; RING_SUM_EQ; RING_MUL_SYM;
      RING_MUL_ASSOC; BEAL_CAL_STATE_MAT_B_INTEGER; BEAL_CAL_ACT_MAT_INTEGER];
    ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; RING_MUL; BEAL_PACKET_OUT;
      BEAL_CAL_STATE_MAT_B_INTEGER; BEAL_CAL_ACT_MAT_INTEGER]]);;

(* Exchange of two finite sums of tests *)
let BEAL_CAL_TEST_SUM_SWAP = prove
 (`!(k:K ring) E (sa:I->bool) (sb:J->bool) (ff:I->J->beal_wp_test).
        FINITE sa /\ FINITE sb /\
        (!i j. i IN sa /\ j IN sb ==> beal_wp_test k E (ff i j))
        ==> beal_wp_test_sum k E sa (\i. beal_wp_test_sum k E sb (\j. ff i j)) =
            beal_wp_test_sum k E sb (\j. beal_wp_test_sum k E sa (\i. ff i j))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MAP_EVERY (MP_TAC o PART_MATCH (lhand o rand)
    BEAL_WP_TEST_SUM_APPLY) [lhand w; rand w]) THEN
  ASM_REWRITE_TAC[BEAL_WP_TEST_SUM] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_CAL_STATE_PACKET_TAPS_EQ = prove
 (`!k emb s q A st a h m.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> beal_packet_taps k q (beal_cal_state_ix s A) (beal_cal_state_p st)
              (beal_cal_mat_kron (ring_of_integers k)
                 (beal_cal_state_mat_b st) (beal_cal_act_mat a)) h m =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\j. beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     {n | n < q}
                     (\n. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            (beal_cal_letter (beal_spectral_input_m s))
                            (\i. beal_cal_state_ask s A st
                                   (\x. beal_cal_state_resp k s q A st a j n
                                          x i)
                                   (h (ixpair j i)) m)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_packet_taps; beal_packet_tap] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [beal_cal_state_ix] THEN
  ASM_SIMP_TAC[BEAL_CAL_TEST_SUM_IXPROD; BEAL_CAL_LETTER_FINITE;
               BEAL_WP_TEST_SUM] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) BEAL_CAL_TEST_SUM_SWAP o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_CAL_LETTER_FINITE; BEAL_WP_TEST_TAP;
               BEAL_PACKET_ROW_TAP; BEAL_CAL_STATE_IX_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_WP_TEST_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_packet_row_tap; beal_cal_state_ask] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; BEAL_CAL_STATE_ROW_EQ_RESP]);;

let BEAL_CAL_STATE_TAPS_EQ = prove
 (`!k emb s q A st a.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> beal_cal_state_taps k s q A st a =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\j. beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     {n | n < q}
                     (\n. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            (beal_cal_letter (beal_spectral_input_m s))
                            (\i. beal_cal_state_ask s A st
                                   (\x. beal_cal_state_resp k s q A st a j n
                                          x i)
                                   (beal_cal_state_d st j +
                                    beal_cal_act_h a i) 0)))`,
  ASM_SIMP_TAC[BEAL_CAL_STATE_PACKET_TAPS_EQ; beal_cal_state_taps;
    TR_BASIC_IXPAIR]);;

let BEAL_CAL_STATE_RESERVE_EQ = prove
 (`!k emb s q A st a m H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        FINITE A /\ beal_cal_state k s q A st /\
        beal_cal_act k (beal_spectral_input_m s) a
        ==> beal_cal_state_reserve k s q A st a m H =
            beal_wp_test_sum k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              A
              (\j. beal_wp_test_sum k
                     (beal_packet_env (beal_cal_state_ix s A)
                                      (beal_cal_state_p st))
                     {n | n < q}
                     (\n. beal_wp_test_sum k
                            (beal_packet_env (beal_cal_state_ix s A)
                                             (beal_cal_state_p st))
                            (beal_cal_letter (beal_spectral_input_m s))
                            (\i. beal_cal_state_ask s A st
                                   (\x. beal_cal_state_resp k s q A st a j n
                                          x i)
                                   H m)))`,
  ASM_SMT_TAC[BEAL_CAL_STATE_PACKET_TAPS_EQ; beal_cal_state_reserve]);;

(* The responses of the idle action (at each letter; beal_cal_state_primed   *)
(* is an integer for all arguments, so nothing else is needed)               *)
let BEAL_CAL_STATE_RESP_IDLE = prove
 (`!k s q A st j n x i.
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_state_resp k s q A st (beal_cal_act_idle k) j n x i =
            beal_cal_state_primed k s q A st j n x i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_state_resp; RMATRIX_APPLY_COMPONENT;
               BEAL_CAL_ACT_IDLE_CLAUSES] THEN
  SUBGOAL_THEN
   `!l. ring_mul (ring_of_integers k)
          (if i = l then ring_1 (ring_of_integers k)
           else ring_0 (ring_of_integers k))
          (beal_cal_state_primed k s q A st j n x l) =
        if l = i then beal_cal_state_primed k s q A st j n x i
        else ring_0 (ring_of_integers k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o LAND_CONV) [EQ_SYM_EQ] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; BEAL_CAL_STATE_PRIMED];
    ASM_REWRITE_TAC[RING_SUM_DELTA; BEAL_CAL_STATE_PRIMED]]);;

(* The responses of an action on the X letters (at each letter) *)
let BEAL_CAL_STATE_RESP_X_ONLY = prove
 (`!k s q A st M h j n x i.
        (!c c'. c IN beal_cal_coord (beal_spectral_input_m s) /\
                c' IN beal_cal_coord (beal_spectral_input_m s)
                ==> M c c' IN ring_carrier (ring_of_integers k)) /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_state_resp k s q A st (beal_cal_act_x_only k M h) j n x
              i =
            ixcase
              (rmatrix_apply (ring_of_integers k)
                 (beal_cal_coord (beal_spectral_input_m s))
                 (beal_cal_coord (beal_spectral_input_m s))
                 M (beal_cal_state_x k s q A st j n x))
              (beal_cal_state_z k s q A st j n x) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_letter] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXCASE; beal_cal_state_resp;
    BEAL_CAL_ACT_X_ONLY_CLAUSES; beal_cal_letter;
    BEAL_CAL_MAT_FROM_BLOCKS_APPLY; BEAL_CAL_COORD_FINITE;
    RMATRIX_APPLY_COMPONENT; BEAL_CAL_RING_SUM_ZERO_ROW;
    BEAL_CAL_RING_SUM_UNIT_ROW; BEAL_CAL_STATE_PRIMED; RING_ADD_RZERO;
    RING_ADD_LZERO; RING_SUM; beal_cal_state_x; beal_cal_state_z]);;

(* The responses of the pure action (at each letter) *)
let BEAL_CAL_STATE_RESP_PURE = prove
 (`!k emb s q A st U t j n x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_state_resp k s q A st (beal_cal_act_pure k s U t) j n x
              i =
            ixcase
              (ixcase
                 (beal_cal_cipher_val k s (beal_cal_state_x k s q A st j n x))
                 (\c. beal_cal_state_x k s q A st j n x (ixinr c)))
              (beal_cal_state_z k s q A st j n x) i`,
  ASM_SMT_TAC[beal_cal_act_pure; BEAL_CAL_STATE_RESP_X_ONLY; BEAL_CAL_CIPHER;
    beal_cal_letter; TR_BASIC_IN_IXSUM; TR_BASIC_IXCASE;
    BEAL_CAL_CIPHER_MUL_VEC; BEAL_CAL_STATE_X]);;

(* The responses of the action beal_cal_act_mix (at each letter) *)
let BEAL_CAL_STATE_RESP_MIX = prove
 (`!k emb s q A st U t v j n x i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        v IN tr_arith_fin_place k /\
        i IN beal_cal_letter (beal_spectral_input_m s)
        ==> beal_cal_state_resp k s q A st (beal_cal_act_mix k s U t v) j n x
              i =
            ixcase
              (ixcase
                 (beal_cal_cipher_val k s
                    (\c. ring_add (ring_of_integers k)
                           (beal_cal_state_x k s q A st j n x c)
                           (beal_cal_state_z k s q A st j n x c)))
                 (beal_cal_flag_val k s v
                    (\c. ring_add (ring_of_integers k)
                           (beal_cal_state_x k s q A st j n x c)
                           (beal_cal_state_z k s q A st j n x c))))
              (beal_cal_state_z k s q A st j n x) i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cal_letter] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXSUM]) THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXCASE; beal_cal_state_resp; BEAL_CAL_ACT_MIX_CLAUSES;
    beal_cal_letter; BEAL_CAL_MAT_FROM_BLOCKS_APPLY;
    BEAL_CAL_COORD_FINITE] THENL
   [ASM_SIMP_TAC[GSYM BEAL_CAL_CIPHER_FLAG_MUL_VEC; RING_ADD;
                 BEAL_CAL_STATE_X; BEAL_CAL_STATE_Z] THEN
    ASM_SMT_TAC[RMATRIX_APPLY_COMPONENT; BEAL_CAL_CIPHER_FLAG; RING_SUM_ADD;
      BEAL_CAL_COORD_FINITE; RING_MUL; BEAL_CAL_STATE_PRIMED;
      RING_SUM_EQ; beal_cal_state_x; beal_cal_state_z; RING_ADD_LDISTRIB];
    ASM_SIMP_TAC[BEAL_CAL_RING_SUM_ZERO_ROW; BEAL_CAL_RING_SUM_UNIT_ROW;
      BEAL_CAL_STATE_PRIMED; RING_ADD_LZERO; beal_cal_state_z]]);;

(* Convert from system-normalized price *)
let BEAL_CAL_STATE_SUM_J_DENOM = prove
 (`!(q:num) A st f.
        FINITE A
        ==> sum A (\j. sum {n | n < q}
                         (\n. beal_angle_omega
                                (beal_packet_angle (beal_cal_state_p st)) *
                              f j)) =
            beal_cal_state_denom q A st * (sum A f / &(CARD A))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_CAL_STATE_SUM_EQ_DENOM; SUM_CONST; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let BEAL_CAL_STATE_SUM_J_CONST = prove
 (`!(q:num) A st c.
        FINITE A
        ==> sum A (\j:idx. sum {n | n < q}
                         (\n. beal_angle_omega
                                (beal_packet_angle (beal_cal_state_p st)) *
                              c)) =
            beal_cal_state_denom q A st * c`,
  ASM_SMT_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
    beal_cal_state_denom]);;

let BEAL_CAL_STATE_DENOM_MUL_RES_COST = prove
 (`!k s q A st a m H.
        FINITE A
        ==> beal_cal_state_denom q A st *
            beal_cal_state_res_cost k s A st a m H =
            sum A (\j. sum {n | n < q}
                         (\n. sum (beal_cal_letter (beal_spectral_input_m s))
                                (\i. beal_angle_omega
                                       (beal_packet_angle
                                          (beal_cal_state_p st)) *
                                     ((H - (beal_cal_state_d st j +
                                            beal_cal_act_h a i)) *
                                      (&(extension_degree
                                           (subfield_generated k {},k) I) *
                                       lib_rlog (&m))))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_cal_state_res_cost;
    GSYM BEAL_CAL_STATE_SUM_J_DENOM; SUM_LMUL]);;

type_invention_error := false;;
