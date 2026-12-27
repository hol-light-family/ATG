(* ========================================================================= *)
(* The data of the width family: a setup (an angle, a batch length q, an     *)
(* auxiliary prime, the factorization of the expansion step D of             *)
(* Beal/beal_width_low.ml, a shape at the auxiliary prime), its stage, the   *)
(* expansion of a leaf by the low digits (x |-> D x + signal z), the         *)
(* leaves, the family, the widths, the static constraints, and the theorem   *)
(* that they are achievable for every large rate, independently of the       *)
(* angle.                                                                    *)
(*                                                                           *)
(*   :beal_width_setup              beal_angle#num#(K->bool)#beal_width_low# *)
(*                                  beal_width_shape, the tuple              *)
(*                                  (angle,q,aux,L,S); validity              *)
(*                                  beal_width_setup k D P                   *)
(*   beal_width_setup_angle P, beal_width_setup_q P, beal_width_setup_aux P, *)
(*   beal_width_setup_l P, beal_width_setup_s P                              *)
(*                                  the components of P                      *)
(*   beal_width_setup_stage k P     the stage: beal_width_low_delta k L and  *)
(*                                  beal_width_shape_m S                     *)
(*   beal_width_setup_packet k P l  the packet with the angle and the stage  *)
(*                                  of P and the leaves l                    *)
(*   beal_width_setup_mix k D P x z j                                        *)
(*                                  D x j + the low signal of z at j         *)
(*   beal_width_setup_expand k D P l                                         *)
(*                                  the expansion of the leaf l by the low   *)
(*                                  digits                                   *)
(*   beal_width_setup_leaf k D P n  the leaves: the leaf of the shape,       *)
(*                                  expanded n times                         *)
(*   beal_width_setup_family k D P  the family: q, the angle, the stage and  *)
(*                                  the leaves                               *)
(*   beal_width_setup_static k D P g e                                       *)
(*                                  the static constraints                   *)
(* The theorems: BEAL_WIDTH_SETUP_POS; BEAL_WIDTH_SETUP_LEAF_ZERO,           *)
(* _LEAF_SUCC, _D_TWO, _D_POS, _WIDTH_EXPAND, _WIDTH (the widths of the      *)
(* leaves); the projections BEAL_WIDTH_SETUP_STATIC_Q_LO, _Q_HI, _M_LE,      *)
(* _STEP_LOG, _LAUNCH_LOG, _WIDTH_ZERO, _SHAPED, _TAME;                      *)
(* BEAL_WIDTH_SETUP_MARGIN_MIX, _POWER_MIX, _POWER_EXPAND, _POWER_LE,        *)
(* _SHAPED, _SIGNAL_LE, _SUM_LE, _GATE_LE, _TAME; BEAL_WIDTH_RATE_POW;       *)
(* BEAL_WIDTH_EXISTS_SETUP.                                                  *)
(*                                                                           *)
(* Encoding (see Beal/beal_width_shape.ml, Beal/beal_width_low.ml).          *)
(* - A setup is a tuple with a validity predicate: its conjuncts are 0 < q   *)
(*   and the typing of aux (a finite place), L (beal_width_low k D L) and S  *)
(*   (beal_width_shape k aux D q S). The expansion step D is an argument of  *)
(*   the operations whose definition uses it (beal_width_setup_mix,          *)
(*   beal_width_setup_expand, beal_width_setup_leaf,                         *)
(*   beal_width_setup_family).                                               *)
(* - A digit string is a code z IN beal_width_low_digits k L q; the alphabet *)
(*   of an expanded leaf is ixprod (alphabet of l) (beal_width_low_digits k  *)
(*   L q), with the components ixfst x and ixsnd x of a letter x.            *)
(* - beal_width_setup_leaf is defined by recursion on n;                     *)
(*   BEAL_WIDTH_SETUP_LEAF_ZERO and _LEAF_SUCC are its clauses.              *)
(* - The static constraints are a predicate on one setup: the conjunction    *)
(*   of eight conditions, with one projection for each. The natural power j  *)
(*   of the rate g is beal_rate_n g j, the real power is beal_rate_r g (&j)  *)
(*   (integer argument). For all sufficiently large g is                     *)
(*   ?g0. !g. beal_rate_le g0 g ==> ... (Beal/beal_rate.ml).                 *)
(* - The common hypotheses (&0 <= B, the bound on the low signals,           *)
(*   beal_width_shape_bounds, &1 <= R, &q <= R) are hypotheses of each       *)
(*   statement that uses them; the bound on the low signals is               *)
(*   !z. z IN beal_width_low_digits k L q ==> beal_width_small k q B         *)
(*   (beal_width_low_signal k L q z).                                        *)
(* - log(&D) is taken under the validity of the setup (1 < D);               *)
(*   beal_width_setup_static contains log(&D) and the logarithm of the       *)
(*   cardinal of the residue field, and the statements that use it           *)
(*   (Beal/beal_width_reduction.ml) have the validity of the setup.          *)
(* - The statements about vectors x, y:num->K have their integrality for     *)
(*   i < q; z is a digit string, j < q, sg IN complex_embeddings k.          *)
(* - BEAL_WIDTH_SETUP_SUM_LE is stated without the hypothesis &1 <= R.       *)
(* Typing statements: BEAL_WIDTH_SETUP_CLAUSES, _AUX, _LOW, _SHAPE           *)
(* (the components and their typing); BEAL_WIDTH_SETUP_STAGE_CLAUSES,        *)
(* BEAL_WIDTH_SETUP_STAGE (a stage), BEAL_WIDTH_SETUP_PACKET (a packet),     *)
(* BEAL_WIDTH_SETUP_MIX (an integer), BEAL_WIDTH_SETUP_EXPAND_CLAUSES,       *)
(* BEAL_WIDTH_SETUP_EXPAND (a leaf), BEAL_WIDTH_SETUP_LEAF (a leaf),         *)
(* BEAL_WIDTH_SETUP_FAMILY_CLAUSES, BEAL_WIDTH_SETUP_FAMILY (a family).      *)
(* Inputs: Beal/beal_width_low.ml (the factorization and its digits);        *)
(* Beal/beal_width_shape_b.ml (for BEAL_WIDTH_EXISTS_SHAPES; with it         *)
(* Beal/beal_width_shape.ml); Beal/beal_width_laws.ml (:beal_width_family,   *)
(* beal_width_family; with it Beal/beal_rate.ml, Beal/beal_packet.ml).       *)
(* Lemmas of the proofs: BEAL_WIDTH_SETUP_EMB (a complex embedding on the    *)
(* integers: sums, products, casts, finite sums), _EMB_NONEMPTY, _AVG_ONE    *)
(* and _AVG_SWAP (means of 1 + f; three nested means exchanged), _LOG_HALF,  *)
(* _START_POS_LE (beal_width_start is not negative), _SIGNAL_MARGIN (the     *)
(* induction for BEAL_WIDTH_SETUP_SIGNAL_LE: the bound with the margin B,    *)
(* for every coordinate and embedding).                                      *)
(* Proofs. BEAL_WIDTH_EXISTS_SETUP takes one rate bound for the sum of the   *)
(* five real quantities (BEAL_RATE_BIG_R) and one for b + M                  *)
(* (BEAL_RATE_BIG_N).                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 59 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_width_low.ml";;
needs "Beal/beal_width_shape_b.ml";;
needs "Beal/beal_width_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The setups: the tuples (angle,q,aux,L,S).                                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_width_setup",
 `:beal_angle#num#(K->bool)#beal_width_low#beal_width_shape`);;

let beal_width_setup_angle = new_definition
 `beal_width_setup_angle (P:beal_width_setup) = FST P`;;

let beal_width_setup_q = new_definition
 `beal_width_setup_q (P:beal_width_setup) = FST(SND P)`;;

let beal_width_setup_aux = new_definition
 `beal_width_setup_aux (P:beal_width_setup) = FST(SND(SND P))`;;

let beal_width_setup_l = new_definition
 `beal_width_setup_l (P:beal_width_setup) = FST(SND(SND(SND P)))`;;

let beal_width_setup_s = new_definition
 `beal_width_setup_s (P:beal_width_setup) = SND(SND(SND(SND P)))`;;

(* The valid setups. The conjuncts: 0 < q; the typing of aux, L, S. *)
let beal_width_setup = new_definition
 `beal_width_setup (k:K ring) (D:num) (P:beal_width_setup) <=>
    0 < beal_width_setup_q P /\
    beal_width_setup_aux P IN tr_arith_fin_place k /\
    beal_width_low k D (beal_width_setup_l P) /\
    beal_width_shape k (beal_width_setup_aux P) D (beal_width_setup_q P)
                     (beal_width_setup_s P)`;;

(* The components of an explicit setup *)
let BEAL_WIDTH_SETUP_CLAUSES = prove
 (`!(g:beal_angle) (q:num) (aux:K->bool) (L:beal_width_low)
    (S:beal_width_shape).
        beal_width_setup_angle (g,q,aux,L,S) = g /\
        beal_width_setup_q (g,q,aux,L,S) = q /\
        beal_width_setup_aux (g,q,aux,L,S) = aux /\
        beal_width_setup_l (g,q,aux,L,S) = L /\
        beal_width_setup_s (g,q,aux,L,S) = S`,
  REWRITE_TAC[beal_width_setup_angle; beal_width_setup_q;
              beal_width_setup_aux; beal_width_setup_l;
              beal_width_setup_s]);;

let BEAL_WIDTH_SETUP_POS = prove
 (`!(k:K ring) D P. beal_width_setup k D P ==> 0 < beal_width_setup_q P`,
  SIMP_TAC[beal_width_setup]);;

(* The typing of aux *)
let BEAL_WIDTH_SETUP_AUX = prove
 (`!(k:K ring) D P.
        beal_width_setup k D P
        ==> beal_width_setup_aux P IN tr_arith_fin_place k`,
  SIMP_TAC[beal_width_setup]);;

(* The typing of L *)
let BEAL_WIDTH_SETUP_LOW = prove
 (`!(k:K ring) D P.
        beal_width_setup k D P ==> beal_width_low k D (beal_width_setup_l P)`,
  SIMP_TAC[beal_width_setup]);;

(* The typing of S *)
let BEAL_WIDTH_SETUP_SHAPE = prove
 (`!(k:K ring) D P.
        beal_width_setup k D P
        ==> beal_width_shape k (beal_width_setup_aux P) D
                             (beal_width_setup_q P) (beal_width_setup_s P)`,
  SIMP_TAC[beal_width_setup]);;

(* ------------------------------------------------------------------------- *)
(* The stage, packets, the expansion, the leaves, the family.                *)
(* ------------------------------------------------------------------------- *)

let beal_width_setup_stage = new_definition
 `beal_width_setup_stage (k:K ring) (P:beal_width_setup) =
    ((beal_width_low_delta k (beal_width_setup_l P),
      beal_width_shape_m (beal_width_setup_s P)):beal_packet_stage)`;;

(* The components of the stage *)
let BEAL_WIDTH_SETUP_STAGE_CLAUSES = prove
 (`!(k:K ring) P.
        beal_packet_stage_delta (beal_width_setup_stage k P) =
        beal_width_low_delta k (beal_width_setup_l P) /\
        beal_packet_stage_m (beal_width_setup_stage k P) =
        beal_width_shape_m (beal_width_setup_s P)`,
  REWRITE_TAC[beal_width_setup_stage; BEAL_PACKET_STAGE_CLAUSES]);;

(* The stage of a setup is a stage *)
let BEAL_WIDTH_SETUP_STAGE = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> beal_packet_is_stage k (beal_width_setup_q P)
                                   (beal_width_setup_stage k P)`,
  ASM_SMT_TAC[beal_width_setup; beal_packet_is_stage;
    BEAL_WIDTH_SETUP_STAGE_CLAUSES; BEAL_WIDTH_LOW_DELTA;
    BEAL_WIDTH_SHAPE_M_INTEGER]);;

let beal_width_setup_packet = new_definition
 `beal_width_setup_packet (k:K ring) (P:beal_width_setup)
                          (l:idx->beal_packet_leaf) =
    ((beal_width_setup_angle P,beal_width_setup_stage k P,l):beal_packet)`;;

(* beal_width_setup_packet k P l is a packet on A *)
let BEAL_WIDTH_SETUP_PACKET = prove
 (`!(k:K ring) D P A l.
        number_field k /\ beal_width_setup k D P /\
        (!a. a IN A ==> beal_packet_is_leaf k (beal_width_setup_q P) (l a))
        ==> beal_packet k (beal_width_setup_q P) A
                        (beal_width_setup_packet k P l)`,
  ASM_SMT_TAC[beal_width_setup_packet; BEAL_PACKET_TUPLE;
    BEAL_WIDTH_SETUP_STAGE]);;

let beal_width_setup_mix = new_definition
 `beal_width_setup_mix (k:K ring) (D:num) (P:beal_width_setup)
                       (x:num->K) (z:idx) (j:num) =
    ring_add (ring_of_integers k)
      (ring_mul (ring_of_integers k)
                (ring_of_num (ring_of_integers k) D) (x j))
      (beal_width_low_signal k (beal_width_setup_l P)
                             (beal_width_setup_q P) z j)`;;

(* beal_width_setup_mix k D P x z j is an integer *)
let BEAL_WIDTH_SETUP_MIX = prove
 (`!(k:K ring) D P x z (j:num).
        number_field k /\ beal_width_setup k D P /\
        x j IN ring_carrier (ring_of_integers k)
        ==> beal_width_setup_mix k D P x z j IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[beal_width_setup_mix; RING_ADD; RING_MUL; RING_OF_NUM;
    BEAL_WIDTH_LOW_SIGNAL; BEAL_WIDTH_SETUP_LOW]);;

(* The expanded leaf: a letter is a letter of l with a digit string *)
let beal_width_setup_expand = new_definition
 `beal_width_setup_expand (k:K ring) (D:num) (P:beal_width_setup)
                          (l:beal_packet_leaf) =
    ((ixprod (beal_packet_leaf_alpha l)
             (beal_width_low_digits k (beal_width_setup_l P)
                                    (beal_width_setup_q P)),
      (\x. beal_width_setup_mix k D P
             (beal_packet_leaf_sig l (ixfst x)) (ixsnd x))):beal_packet_leaf)`;;

(* The components of an expanded leaf *)
let BEAL_WIDTH_SETUP_EXPAND_CLAUSES = prove
 (`!(k:K ring) D P l.
        beal_packet_leaf_alpha (beal_width_setup_expand k D P l) =
        ixprod (beal_packet_leaf_alpha l)
               (beal_width_low_digits k (beal_width_setup_l P)
                                      (beal_width_setup_q P)) /\
        (!x. beal_packet_leaf_sig (beal_width_setup_expand k D P l) x =
             beal_width_setup_mix k D P
               (beal_packet_leaf_sig l (ixfst x)) (ixsnd x))`,
  REWRITE_TAC[beal_width_setup_expand; BEAL_PACKET_LEAF_CLAUSES]);;

(* An expanded leaf is a leaf *)
let BEAL_WIDTH_SETUP_EXPAND = prove
 (`!(k:K ring) D P l.
        number_field k /\ beal_width_setup k D P /\
        beal_packet_is_leaf k (beal_width_setup_q P) l
        ==> beal_packet_is_leaf k (beal_width_setup_q P)
                                  (beal_width_setup_expand k D P l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  UNDISCH_TAC
   `beal_packet_is_leaf (k:K ring) (beal_width_setup_q (P:beal_width_setup))
                        l` THEN
  REWRITE_TAC[beal_packet_is_leaf; BEAL_WIDTH_SETUP_EXPAND_CLAUSES] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; BEAL_WIDTH_LOW_DIGITS_FINITE;
    TR_BASIC_IXPROD_EQ_EMPTY; BEAL_WIDTH_LOW_DIGITS_NONEMPTY;
    BEAL_WIDTH_SETUP_MIX; TR_BASIC_IXPROD_FST_SND]);;

(* The leaves: the leaf of the shape, expanded n times *)
let beal_width_setup_leaf = new_recursive_definition num_RECURSION
 `beal_width_setup_leaf (k:K ring) (D:num) (P:beal_width_setup) 0 =
    beal_width_shape_leaf k (beal_width_setup_aux P)
                            (beal_width_setup_s P) /\
  beal_width_setup_leaf k D P (SUC n) =
    beal_width_setup_expand k D P (beal_width_setup_leaf k D P n)`;;

(* beal_width_setup_leaf k D P n is a leaf *)
let BEAL_WIDTH_SETUP_LEAF = prove
 (`!(k:K ring) D P (n:num).
        number_field k /\ beal_width_setup k D P
        ==> beal_packet_is_leaf k (beal_width_setup_q P)
                                  (beal_width_setup_leaf k D P n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[beal_width_setup_leaf; BEAL_WIDTH_SHAPE_LEAF;
    BEAL_WIDTH_SETUP_AUX; BEAL_WIDTH_SETUP_SHAPE; BEAL_WIDTH_SETUP_EXPAND]);;

let beal_width_setup_family = new_definition
 `beal_width_setup_family (k:K ring) (D:num) (P:beal_width_setup) =
    ((beal_width_setup_q P,beal_width_setup_angle P,
      beal_width_setup_stage k P,
      beal_width_setup_leaf k D P):beal_width_family)`;;

(* The components of the family *)
let BEAL_WIDTH_SETUP_FAMILY_CLAUSES = prove
 (`!(k:K ring) D P.
        beal_width_family_q (beal_width_setup_family k D P) =
        beal_width_setup_q P /\
        beal_width_family_angle (beal_width_setup_family k D P) =
        beal_width_setup_angle P /\
        beal_width_family_stage (beal_width_setup_family k D P) =
        beal_width_setup_stage k P /\
        beal_width_family_leaf (beal_width_setup_family k D P) =
        beal_width_setup_leaf k D P`,
  REWRITE_TAC[beal_width_setup_family; BEAL_WIDTH_FAMILY_CLAUSES]);;

(* beal_width_setup_family k D P is a family *)
let BEAL_WIDTH_SETUP_FAMILY = prove
 (`!(k:K ring) D P.
        number_field k /\ beal_width_setup k D P
        ==> beal_width_family k (beal_width_setup_family k D P)`,
  ASM_SMT_TAC[beal_width_setup_family; BEAL_WIDTH_FAMILY_TUPLE;
    BEAL_WIDTH_SETUP_STAGE; BEAL_WIDTH_SETUP_LEAF]);;

let BEAL_WIDTH_SETUP_LEAF_ZERO = prove
 (`!(k:K ring) D P.
        beal_width_setup_leaf k D P 0 =
        beal_width_shape_leaf k (beal_width_setup_aux P)
                                (beal_width_setup_s P)`,
  REWRITE_TAC[beal_width_setup_leaf]);;

let BEAL_WIDTH_SETUP_LEAF_SUCC = prove
 (`!(k:K ring) D P (n:num).
        beal_width_setup_leaf k D P (n + 1) =
        beal_width_setup_expand k D P (beal_width_setup_leaf k D P n)`,
  REWRITE_TAC[GSYM ADD1; beal_width_setup_leaf]);;

let BEAL_WIDTH_SETUP_D_TWO = prove
 (`!(k:K ring) D P. beal_width_setup k D P ==> &2 <= &D`,
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_LOW; BEAL_WIDTH_LOW_GT]);;

let BEAL_WIDTH_SETUP_D_POS = prove
 (`!(k:K ring) D P. beal_width_setup k D P ==> &0 < &D`,
  ASM_SMT_TAC[BEAL_WIDTH_SETUP_D_TWO]);;

let BEAL_WIDTH_SETUP_WIDTH_EXPAND = prove
 (`!(k:K ring) D P l.
        number_field k /\ beal_width_setup k D P /\
        beal_packet_is_leaf k (beal_width_setup_q P) l
        ==> beal_packet_leaf_width k (beal_width_setup_q P)
              (beal_width_setup_expand k D P l) =
            beal_packet_leaf_width k (beal_width_setup_q P) l + log(&D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_D_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  UNDISCH_TAC
   `beal_packet_is_leaf (k:K ring) (beal_width_setup_q (P:beal_width_setup))
                        l` THEN
  REWRITE_TAC[beal_packet_is_leaf] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_packet_leaf_width; BEAL_WIDTH_SETUP_EXPAND_CLAUSES;
    TR_BASIC_CARD_IXPROD; BEAL_WIDTH_LOW_DIGITS_FINITE;
    BEAL_WIDTH_LOW_CARD_DIGITS; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN
   `&0 < &(CARD(beal_packet_leaf_alpha (l:beal_packet_leaf)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_POW_LT; LOG_POW] THEN
  SUBGOAL_THEN
   `~(&(beal_width_setup_q (P:beal_width_setup)) = &0) /\
    ~(&(extension_degree (subfield_generated (k:K ring) {},k) I) = &0)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    CONV_TAC REAL_FIELD]);;

let BEAL_WIDTH_SETUP_WIDTH = prove
 (`!(k:K ring) D P (n:num).
        number_field k /\ beal_width_setup k D P
        ==> beal_packet_leaf_width k (beal_width_setup_q P)
              (beal_width_setup_leaf k D P n) =
            beal_width_start k (beal_width_setup_aux P) + &n * log(&D)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[beal_width_setup_leaf; BEAL_WIDTH_SHAPE_WIDTH;
    BEAL_WIDTH_SETUP_AUX;
    BEAL_WIDTH_SETUP_SHAPE; BEAL_WIDTH_SETUP_POS; BEAL_WIDTH_SETUP_WIDTH_EXPAND;
    BEAL_WIDTH_SETUP_LEAF]);;

(* The static constraints, no price statements (the conjunction of eight     *)
(* conditions)                                                               *)
let beal_width_setup_static = new_definition
 `beal_width_setup_static (k:K ring) (D:num) (P:beal_width_setup)
                          (g:beal_rate) (e:real) <=>
    beal_rate_n g 10000000 <= beal_width_setup_q P /\
    beal_width_setup_q P <= beal_rate_n g 100000000 /\
    (!i. i IN beal_width_low_iota (beal_width_setup_l P)
         ==> beal_width_low_m (beal_width_setup_l P) i <= beal_rate_n g 1) /\
    &(extension_degree (subfield_generated k {},k) I) * log(&D) <=
    beal_rate_r g (&1) /\
    log(&(CARD(ring_carrier(beal_width_res k (beal_width_setup_aux P))))) <=
    beal_rate_r g (&1) /\
    beal_packet_leaf_width k (beal_width_setup_q P)
                           (beal_width_setup_leaf k D P 0) <=
    beal_rate_r g (&10) /\
    (!n:num. beal_packet_leaf_shaped k (beal_width_setup_q P)
               (beal_width_setup_leaf k D P n) e) /\
    (!n:num. beal_packet_stage_tame k (beal_width_setup_q P)
               (beal_width_setup_stage k P)
               (beal_width_setup_leaf k D P n) (beal_rate_r g (&10)))`;;

let BEAL_WIDTH_SETUP_STATIC_Q_LO = prove
 (`!(k:K ring) D P g e.
        beal_width_setup_static k D P g e
        ==> beal_rate_n g 10000000 <= beal_width_setup_q P`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_Q_HI = prove
 (`!(k:K ring) D P g e.
        beal_width_setup_static k D P g e
        ==> beal_width_setup_q P <= beal_rate_n g 100000000`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_M_LE = prove
 (`!(k:K ring) D P g e i.
        beal_width_setup_static k D P g e /\
        i IN beal_width_low_iota (beal_width_setup_l P)
        ==> beal_width_low_m (beal_width_setup_l P) i <= beal_rate_n g 1`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_STEP_LOG = prove
 (`!(k:K ring) D P g e.
        beal_width_setup_static k D P g e
        ==> &(extension_degree (subfield_generated k {},k) I) * log(&D) <=
            beal_rate_r g (&1)`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_LAUNCH_LOG = prove
 (`!(k:K ring) D P g e.
        beal_width_setup_static k D P g e
        ==> log(&(CARD(ring_carrier
                        (beal_width_res k (beal_width_setup_aux P))))) <=
            beal_rate_r g (&1)`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_WIDTH_ZERO = prove
 (`!(k:K ring) D P g e.
        beal_width_setup_static k D P g e
        ==> beal_packet_leaf_width k (beal_width_setup_q P)
                                   (beal_width_setup_leaf k D P 0) <=
            beal_rate_r g (&10)`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_SHAPED = prove
 (`!(k:K ring) D P g e (n:num).
        beal_width_setup_static k D P g e
        ==> beal_packet_leaf_shaped k (beal_width_setup_q P)
              (beal_width_setup_leaf k D P n) e`,
  SIMP_TAC[beal_width_setup_static]);;

let BEAL_WIDTH_SETUP_STATIC_TAME = prove
 (`!(k:K ring) D P g e (n:num).
        beal_width_setup_static k D P g e
        ==> beal_packet_stage_tame k (beal_width_setup_q P)
              (beal_width_setup_stage k P)
              (beal_width_setup_leaf k D P n) (beal_rate_r g (&10))`,
  SIMP_TAC[beal_width_setup_static]);;

(* ------------------------------------------------------------------------- *)
(* Preserving margins.                                                       *)
(* ------------------------------------------------------------------------- *)

(* A complex embedding on the integers of K: the homomorphism laws in the    *)
(* form used below                                                           *)
let BEAL_WIDTH_SETUP_EMB = prove
 (`!(k:K ring) sg.
        sg IN complex_embeddings k
        ==> (!x y. x IN ring_carrier (ring_of_integers k) /\
                   y IN ring_carrier (ring_of_integers k)
                   ==> sg (ring_add (ring_of_integers k) x y) = sg x + sg y) /\
            (!x y. x IN ring_carrier (ring_of_integers k) /\
                   y IN ring_carrier (ring_of_integers k)
                   ==> sg (ring_mul (ring_of_integers k) x y) = sg x * sg y) /\
            (!n. sg (ring_of_num (ring_of_integers k) n) = Cx(&n)) /\
            sg (ring_0 (ring_of_integers k)) = Cx(&0) /\
            (!(s:num->bool) f.
                   FINITE s /\
                   (!i. i IN s ==> f i IN ring_carrier (ring_of_integers k))
                   ==> sg (ring_sum (ring_of_integers k) s f) =
                       vsum s (\i. sg (f i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:K ring` RING_OF_INTEGERS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; COMPLEX_RING_CLAUSES];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES];
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; COMPLEX_RING_OF_NUM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`k:K ring`; `complex_ring`; `sg:K->complex`]
      (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
    ASM_SMT_TAC[COMPLEX_RING_SUM; o_DEF]]);;

let BEAL_WIDTH_SETUP_MARGIN_MIX = prove
 (`!(k:K ring) D P B x z (j:num) sg.
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        (!i. i < beal_width_setup_q P
             ==> x i IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P) /\
        j < beal_width_setup_q P /\ sg IN complex_embeddings k
        ==> norm(sg (beal_width_setup_mix k D P x z j)) + B <=
            &D * (norm(sg (x j)) + B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_D_TWO) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_EMB) THEN
  ASM_SIMP_TAC[beal_width_setup_mix; RING_MUL; RING_OF_NUM;
    BEAL_WIDTH_LOW_SIGNAL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `norm(a + b:complex) <= norm a + norm b /\ norm a = d * n /\
    norm b <= B /\ &2 * B <= d * B
    ==> norm(a + b) + B <= d * (n + B)`) THEN
  ASM_SMT_TAC[NORM_TRIANGLE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
    REAL_LE_RMUL; beal_width_small]);;

let BEAL_WIDTH_SETUP_POWER_MIX = prove
 (`!(k:K ring) D P B x z.
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        (!i. i < beal_width_setup_q P
             ==> x i IN ring_carrier (ring_of_integers k)) /\
        z IN beal_width_low_digits k (beal_width_setup_l P)
                                   (beal_width_setup_q P)
        ==> beal_width_power k (beal_width_setup_q P) B
              (beal_width_setup_mix k D P x z) <=
            &D pow 2 * beal_width_power k (beal_width_setup_q P) B x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_D_TWO) THEN
  REWRITE_TAC[beal_width_power; real_div; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS;
    GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS;
    GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&1 <= d2 /\ a <= d2 * b ==> &1 + a <= d2 * (&1 + b)`) THEN
  ASM_SMT_TAC[REAL_POW_LE_1; REAL_POW_MUL; REAL_POW_LE2; NORM_POS_LE;
    BEAL_WIDTH_SETUP_MARGIN_MIX]);;

let BEAL_WIDTH_SETUP_POWER_EXPAND = prove
 (`!(k:K ring) D P B l.
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_packet_is_leaf k (beal_width_setup_q P) l
        ==> sum (beal_packet_leaf_alpha (beal_width_setup_expand k D P l))
                (\y. beal_width_power k (beal_width_setup_q P) B
                       (beal_packet_leaf_sig
                          (beal_width_setup_expand k D P l) y)) /
            &(CARD(beal_packet_leaf_alpha
                     (beal_width_setup_expand k D P l))) <=
            &D pow 2 *
            sum (beal_packet_leaf_alpha l)
                (\x. beal_width_power k (beal_width_setup_q P) B
                       (beal_packet_leaf_sig l x)) /
            &(CARD(beal_packet_leaf_alpha l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`;
                 `beal_width_setup_q (P:beal_width_setup)`]
    BEAL_WIDTH_LOW_DIGITS_FINITE) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `beal_width_setup_l (P:beal_width_setup)`;
                 `beal_width_setup_q (P:beal_width_setup)`]
    BEAL_WIDTH_LOW_DIGITS_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC
   `beal_packet_is_leaf (k:K ring) (beal_width_setup_q (P:beal_width_setup))
                        l` THEN
  REWRITE_TAC[beal_packet_is_leaf] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_EXPAND_CLAUSES; RH_PRICE_ARCH_SUM_IXPROD_LEMMA;
    TR_BASIC_CARD_IXPROD; TR_BASIC_IXPAIR; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `&0 < &(CARD(beal_packet_leaf_alpha (l:beal_packet_leaf))) /\
    &0 < &(CARD(beal_width_low_digits (k:K ring) (beal_width_setup_l P)
                  (beal_width_setup_q (P:beal_width_setup))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (beal_packet_leaf_alpha (l:beal_packet_leaf)) (\x.
    &(CARD(beal_width_low_digits (k:K ring) (beal_width_setup_l P)
    (beal_width_setup_q (P:beal_width_setup)))) * (&D pow 2 * beal_width_power k
    (beal_width_setup_q P) B (beal_packet_leaf_sig l x))) /
    (&(CARD(beal_packet_leaf_alpha l)) * &(CARD(beal_width_low_digits k
    (beal_width_setup_l P) (beal_width_setup_q P))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_LE_MUL; SUM_LE;
     SUM_BOUND; BEAL_WIDTH_SETUP_POWER_MIX];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < &(CARD(beal_packet_leaf_alpha (l:beal_packet_leaf)))` THEN
    UNDISCH_TAC
     `&0 < &(CARD(beal_width_low_digits (k:K ring) (beal_width_setup_l P)
                    (beal_width_setup_q (P:beal_width_setup))))` THEN
    CONV_TAC REAL_FIELD]);;

let BEAL_WIDTH_SETUP_POWER_LE = prove
 (`!(k:K ring) D P B C e (n:num).
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_width_shape_bounds k (beal_width_setup_aux P)
          (beal_width_setup_q P) (beal_width_setup_s P) B e C
        ==> sum (beal_packet_leaf_alpha (beal_width_setup_leaf k D P n))
                (\x. beal_width_power k (beal_width_setup_q P) B
                       (beal_packet_leaf_sig
                          (beal_width_setup_leaf k D P n) x)) /
            &(CARD(beal_packet_leaf_alpha (beal_width_setup_leaf k D P n))) <=
            exp(beal_packet_leaf_width k (beal_width_setup_q P)
                  (beal_width_setup_leaf k D P n) +
                beal_width_sphere_term k + e) pow 2`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_D_POS) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_SETUP_WIDTH; REAL_MUL_LZERO; REAL_ADD_RID;
      beal_width_setup_leaf; BEAL_WIDTH_SHAPE_LEAF_CLAUSES;
      BEAL_WIDTH_SHAPE_BOUNDS_POWER_LE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_setup_leaf] THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `B:real`;
                 `beal_width_setup_leaf (k:K ring) D P n`]
    BEAL_WIDTH_SETUP_POWER_EXPAND) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_LEAF] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_WIDTH_EXPAND; BEAL_WIDTH_SETUP_LEAF] THEN
  SUBGOAL_THEN
   `exp((beal_packet_leaf_width (k:K ring) (beal_width_setup_q P)
           (beal_width_setup_leaf k D P n) + log(&D)) +
        beal_width_sphere_term k + e) =
    &D * exp(beal_packet_leaf_width k (beal_width_setup_q P)
               (beal_width_setup_leaf k D P n) +
             beal_width_sphere_term k + e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(w + l) + s + e:real = l + (w + s + e)`] THEN
    ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_MUL; REAL_LE_LMUL; REAL_LE_POW_2]);;

(* The mean of 1 + f over a finite nonempty set *)
let BEAL_WIDTH_SETUP_AVG_ONE = prove
 (`!(s:A->bool) f.
        FINITE s /\ ~(s = {})
        ==> sum s (\x. &1 + f x) / &(CARD s) = &1 + sum s f / &(CARD s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_CONST] THEN
  SUBGOAL_THEN `~(&(CARD(s:A->bool)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; CONV_TAC REAL_FIELD]);;

(* Three nested means: the constant 1 comes out and the outer mean moves in *)
let BEAL_WIDTH_SETUP_AVG_SWAP = prove
 (`!(a:A->bool) (b:B->bool) (c:C->bool) (g:A->B->C->real).
        FINITE a /\ ~(a = {}) /\ FINITE b /\ ~(b = {}) /\
        FINITE c /\ ~(c = {})
        ==> &1 + sum b (\i. sum c (\sg. sum a (\x. g x i sg) / &(CARD a)) /
                            &(CARD c)) / &(CARD b) =
            sum a (\x. sum b (\i. sum c (\sg. &1 + g x i sg) / &(CARD c)) /
                       &(CARD b)) / &(CARD a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WIDTH_SETUP_AVG_ONE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[real_div; SUM_RMUL] THEN
  SUBGOAL_THEN
   `sum b (\i. sum c (\sg. sum a (\x. g x i sg))) =
    sum a (\x. sum b (\i. sum c (\sg. (g:A->B->C->real) x i sg)))`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_AC]] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`\(x:A) (i:B). sum c (\sg:C. (g:A->B->C->real) x i sg)`;
    `a:A->bool`; `b:B->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\(x:A) (sg:C). (g:A->B->C->real) x i sg`;
    `a:A->bool`; `c:C->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[]);;

(* Half the logarithm of a positive number below a squared exponential *)
let BEAL_WIDTH_SETUP_LOG_HALF = prove
 (`!x t. &0 < x /\ x <= exp t pow 2 ==> log x / &2 <= t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:real`; `exp t pow 2`] LOG_MONO_LE_IMP) THEN
  ASM_SIMP_TAC[LOG_POW; REAL_EXP_POS_LT; LOG_EXP] THEN REAL_ARITH_TAC);;

(* The complex embeddings of a number field: a finite nonempty set *)
let BEAL_WIDTH_SETUP_EMB_NONEMPTY = prove
 (`!k:K ring. number_field k
              ==> FINITE (complex_embeddings k) /\
                  ~(complex_embeddings k = {})`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE;
    NUMBER_FIELD_DEGREE_POS; HAS_SIZE; CARD_CLAUSES]);;

let BEAL_WIDTH_SETUP_SHAPED = prove
 (`!(k:K ring) D P B C e (n:num).
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_width_shape_bounds k (beal_width_setup_aux P)
          (beal_width_setup_q P) (beal_width_setup_s P) B e C
        ==> beal_packet_leaf_shaped k (beal_width_setup_q P)
              (beal_width_setup_leaf k D P n) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_EMB_NONEMPTY) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_POWER_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_LEAF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `R = beal_width_setup_leaf (k:K ring) D P n` THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  REWRITE_TAC[beal_packet_is_leaf] THEN STRIP_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_packet_leaf_shaped; GSYM beal_width_sphere_term] THEN
  ABBREV_TAC
   `tt = beal_packet_leaf_width (k:K ring) q R +
         beal_width_sphere_term k + e` THEN
  MP_TAC(ISPECL
   [`beal_packet_leaf_alpha (R:beal_packet_leaf)`; `{i:num | i < q}`;
    `complex_embeddings (k:K ring)`;
    `\(x:idx) (i:num) (sg:K->complex).
        norm(sg (beal_packet_leaf_sig (R:beal_packet_leaf) x i)) pow 2`]
   BEAL_WIDTH_SETUP_AVG_SWAP) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC(SYM th)) THEN
  MATCH_MP_TAC BEAL_WIDTH_SETUP_LOG_HALF THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; SUM_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `b <= c ==> a <= b ==> a <= c`)) THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_width_power; real_div] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
  MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; SUM_LE; REAL_LE_LADD;
    REAL_POW_LE2; NORM_POS_LE]);;

(* The width at the auxiliary prime is not negative *)
let BEAL_WIDTH_SETUP_START_POS_LE = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> &0 <= beal_width_start k v`,
  ASM_SMT_TAC[beal_width_start; REAL_LE_DIV; LOG_POS; CARD_EQ_0;
    BEAL_WIDTH_RES_FINITE; RING_CARRIER_NONEMPTY]);;

(* Induction for BEAL_WIDTH_SETUP_SIGNAL_LE: the margin B is carried along *)
let BEAL_WIDTH_SETUP_SIGNAL_MARGIN = prove
 (`!(k:K ring) D P B C e R (n:num) x (j:num) sg.
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_width_shape_bounds k (beal_width_setup_aux P)
          (beal_width_setup_q P) (beal_width_setup_s P) B e C /\
        &0 <= R /\ C + B <= R /\
        x IN beal_packet_leaf_alpha (beal_width_setup_leaf k D P n) /\
        j < beal_width_setup_q P /\ sg IN complex_embeddings k
        ==> norm(sg (beal_packet_leaf_sig (beal_width_setup_leaf k D P n) x j)) +
            B <=
            R * exp(beal_packet_leaf_width k (beal_width_setup_q P)
                      (beal_width_setup_leaf k D P n))`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPLICATE_TAC 7 DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_D_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_AUX) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[BEAL_WIDTH_SETUP_WIDTH; REAL_MUL_LZERO; REAL_ADD_RID;
      beal_width_setup_leaf; BEAL_WIDTH_SHAPE_LEAF_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`;
                   `beal_width_setup_q (P:beal_width_setup)`;
                   `beal_width_setup_s (P:beal_width_setup)`;
                   `B:real`; `e:real`; `C:real`; `x:idx`]
      BEAL_WIDTH_SHAPE_BOUNDS_SIGNAL) THEN
    ASM_REWRITE_TAC[beal_width_small] THEN
    DISCH_THEN(MP_TAC o SPECL [`j:num`; `sg:K->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `beal_width_setup_aux (P:beal_width_setup)`]
      BEAL_WIDTH_SETUP_START_POS_LE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `&0 <= s ==> &1 + s <= exp s
                 ==> &1 <= exp s`)) THEN
    REWRITE_TAC[REAL_EXP_LE_X] THEN
    DISCH_THEN(MP_TAC o SPEC `R:real` o MATCH_MP (ONCE_REWRITE_RULE
      [IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_packet_is_leaf (k:K ring) (beal_width_setup_q P)
      (beal_width_setup_leaf k D P n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WIDTH_SETUP_LEAF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_width_setup_leaf; BEAL_WIDTH_SETUP_WIDTH_EXPAND;
    BEAL_WIDTH_SETUP_EXPAND_CLAUSES] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `B:real`;
                 `beal_packet_leaf_sig
                    (beal_width_setup_leaf (k:K ring) D P n) (ixfst x)`;
                 `ixsnd (x:idx)`; `j:num`; `sg:K->complex`]
    BEAL_WIDTH_SETUP_MARGIN_MIX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PACKET_LEAF_SIG_INTEGER];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG] THEN
  MATCH_MP_TAC(REAL_ARITH
   `d * x <= d * (r * w) ==> d * x <= r * w * d`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let BEAL_WIDTH_SETUP_SIGNAL_LE = prove
 (`!(k:K ring) D P B C e R (n:num) x.
        number_field k /\ beal_width_setup k D P /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_width_shape_bounds k (beal_width_setup_aux P)
          (beal_width_setup_q P) (beal_width_setup_s P) B e C /\
        &0 <= R /\ C + B <= R /\
        x IN beal_packet_leaf_alpha (beal_width_setup_leaf k D P n)
        ==> beal_width_small k (beal_width_setup_q P)
              (R * exp(beal_packet_leaf_width k (beal_width_setup_q P)
                         (beal_width_setup_leaf k D P n)))
              (beal_packet_leaf_sig (beal_width_setup_leaf k D P n) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[beal_width_small] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `sg:K->complex`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_SIGNAL_MARGIN) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Gate size.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_SETUP_SUM_LE = prove
 (`!(k:K ring) D P R (f:num->K) sg u.
        number_field k /\ beal_width_setup k D P /\
        &(beal_width_setup_q P) <= R /\
        (!i. i < beal_width_setup_q P
             ==> f i IN ring_carrier (ring_of_integers k)) /\
        sg IN complex_embeddings k /\ &0 <= u /\
        (!i. i < beal_width_setup_q P ==> norm(sg (f i)) <= u)
        ==> norm(sg (ring_sum (ring_of_integers k)
                              {i | i < beal_width_setup_q P} f)) <= R * u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_EMB) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  TRANS_TAC REAL_LE_TRANS `&(beal_width_setup_q (P:beal_width_setup)) * u` THEN
  ASM_SIMP_TAC[REAL_LE_RMUL] THEN
  ASM_SMT_TAC[VSUM_NORM_LE; FINITE_NUMSEG_LT; SUM_CONST;
    CARD_NUMSEG_LT]);;

let BEAL_WIDTH_SETUP_GATE_LE = prove
 (`!(k:K ring) D P R x y u.
        number_field k /\ beal_width_setup k D P /\
        &1 <= R /\ &(beal_width_setup_q P) <= R /\
        (!i:num. i < beal_width_setup_q P
                 ==> beal_width_small k (beal_width_setup_q P) R
                       (beal_width_shape_m (beal_width_setup_s P) i)) /\
        (!sg. sg IN complex_embeddings k
              ==> norm(sg (beal_width_low_delta k (beal_width_setup_l P))) <=
                  R) /\
        (!i. i < beal_width_setup_q P
             ==> x i IN ring_carrier (ring_of_integers k) /\
                 y i IN ring_carrier (ring_of_integers k)) /\
        &0 <= u /\
        beal_width_small k (beal_width_setup_q P) (R * u) x /\
        beal_width_small k (beal_width_setup_q P) (R * u) y
        ==> beal_width_small k (beal_width_setup_q P) (R pow 9 * u pow 2)
              (beal_packet_stage_gate k (beal_width_setup_q P)
                 (beal_width_setup_stage k P) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_SHAPE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_LOW) THEN
  SUBGOAL_THEN
   `beal_width_low_delta (k:K ring) (beal_width_setup_l P) IN
    ring_carrier (ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_WIDTH_LOW_DELTA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < beal_width_setup_q (P:beal_width_setup) /\
          j < beal_width_setup_q P
          ==> beal_width_shape_m (beal_width_setup_s P) i j IN
              ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_WIDTH_SHAPE_M_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = beal_width_setup_q (P:beal_width_setup)` THEN
  ABBREV_TAC
   `M:num->num->K = beal_width_shape_m (beal_width_setup_s P)` THEN
  ABBREV_TAC `d = beal_width_low_delta (k:K ring) (beal_width_setup_l P)` THEN
  SUBGOAL_THEN
   `!(f:num->K) sg u.
        (!i. i < q ==> f i IN ring_carrier (ring_of_integers k)) /\
        sg IN complex_embeddings k /\ &0 <= u /\
        (!i. i < q ==> norm(sg (f i)) <= u)
        ==> norm(sg (ring_sum (ring_of_integers k) {i | i < q} f)) <= R * u`
  (LABEL_TAC "sumle") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `D:num`; `P:beal_width_setup`; `R:real`; `f:num->K`;
      `sg:K->complex`; `u':real`] BEAL_WIDTH_SETUP_SUM_LE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:num->K.
        (!i. i < q ==> z i IN ring_carrier (ring_of_integers k)) /\
        beal_width_small k q (R * u) z
        ==> !i sg. i < q /\ sg IN complex_embeddings k
                   ==> rmatrix_apply (ring_of_integers k)
                         {i | i < q} {j | j < q} M z i IN
                       ring_carrier (ring_of_integers k) /\
                       norm(sg (rmatrix_apply (ring_of_integers k)
                                  {i | i < q} {j | j < q} M z i)) <=
                       R * (R * (R * u))`
  (LABEL_TAC "hv") THENL
   [X_GEN_TAC `z:num->K` THEN REWRITE_TAC[beal_width_small] THEN
    STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[rmatrix_apply; RESTRICTION; IN_ELIM_THM; RING_SUM] THEN
    ASM_SMT_TAC[BEAL_WIDTH_SETUP_EMB; RING_MUL; COMPLEX_NORM_MUL;
      REAL_LE_MUL2; NORM_POS_LE; beal_width_small];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_small] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `sg:K->complex`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_packet_stage_gate; beal_packet_stage_mul;
    BEAL_WIDTH_SETUP_STAGE_CLAUSES] THEN
  REMOVE_THEN "hv" (fun th ->
    MP_TAC(SPEC `y:num->K` th) THEN MP_TAC(SPEC `x:num->K` th)) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `X = rmatrix_apply (ring_of_integers (k:K ring))
          {i:num | i < q} {j:num | j < q} (M:num->num->K) (x:num->K)` THEN
  ABBREV_TAC
   `Y = rmatrix_apply (ring_of_integers (k:K ring))
          {i:num | i < q} {j:num | j < q} (M:num->num->K) (y:num->K)` THEN
  SUBGOAL_THEN
   `R pow 9 * u pow 2 =
    R * (R * (R * ((R * (R * (R * u))) * (R * (R * (R * u))))))`
  SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= R * (R * (R * u))` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  ABBREV_TAC `V = R * (R * (R * u))` THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_WIDTH_SETUP_EMB) THEN
  USE_THEN "sumle" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUM; REAL_LE_MUL] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "sumle" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN CONJ_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_0; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
               REAL_ABS_NUM; REAL_LE_MUL] THENL
   [TRANS_TAC REAL_LE_TRANS `&1 * (V * V)` THEN
    ASM_SMT_TAC[REAL_MUL_LID; REAL_LE_MUL2; NORM_POS_LE; REAL_LE_MUL];
    ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_LE_MUL]]);;

let BEAL_WIDTH_SETUP_TAME = prove
 (`!(k:K ring) D P R B e C c (n:num).
        number_field k /\ beal_width_setup k D P /\
        &1 <= R /\ &(beal_width_setup_q P) <= R /\ &0 <= B /\
        (!z. z IN beal_width_low_digits k (beal_width_setup_l P)
                                        (beal_width_setup_q P)
             ==> beal_width_small k (beal_width_setup_q P) B
                   (beal_width_low_signal k (beal_width_setup_l P)
                                          (beal_width_setup_q P) z)) /\
        beal_width_shape_bounds k (beal_width_setup_aux P)
          (beal_width_setup_q P) (beal_width_setup_s P) B e C /\
        C + B <= R /\
        (!sg. sg IN complex_embeddings k
              ==> norm(sg (beal_width_low_delta k (beal_width_setup_l P))) <=
                  R) /\
        R pow 9 <= exp c
        ==> beal_packet_stage_tame k (beal_width_setup_q P)
              (beal_width_setup_stage k P)
              (beal_width_setup_leaf k D P n) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN beal_packet_leaf_alpha (beal_width_setup_leaf (k:K ring) D P n)
        ==> beal_width_small k (beal_width_setup_q P)
              (R * exp(beal_packet_leaf_width k (beal_width_setup_q P)
                         (beal_width_setup_leaf k D P n)))
              (beal_packet_leaf_sig (beal_width_setup_leaf k D P n) x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SETUP_SIGNAL_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_SETUP_LEAF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = beal_width_setup_leaf (k:K ring) D P n` THEN
  ABBREV_TAC
   `w = beal_packet_leaf_width (k:K ring)
          (beal_width_setup_q (P:beal_width_setup)) (l:beal_packet_leaf)` THEN
  REWRITE_TAC[beal_packet_is_leaf] THEN STRIP_TAC THEN
  SUBGOAL_THEN `R <= exp c` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `R pow 9` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_packet_stage_tame] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:idx` o
      check (free_in `R:real` o concl)) THEN
    ASM_REWRITE_TAC[beal_width_small] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `sg:K->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `D:num`; `P:beal_width_setup`; `R:real`;
    `beal_packet_leaf_sig (l:beal_packet_leaf) x`;
    `beal_packet_leaf_sig (l:beal_packet_leaf) y`; `exp w`]
   BEAL_WIDTH_SETUP_GATE_LE) THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WIDTH_SHAPE_BOUNDS_MAT; beal_width_small];
    ALL_TAC] THEN
  REWRITE_TAC[beal_width_small] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `sg:K->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_POW_2; REAL_LE_RMUL; REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Existence.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_RATE_POW = prove
 (`!g. beal_rate_r g (&100000000) pow 9 <= exp(beal_rate_r g (&10))`,
  GEN_TAC THEN REWRITE_TAC[BEAL_RATE_R_POW] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  MP_TAC(SPECL [`g:beal_rate`; `&900000000:int`] BEAL_RATE_R_POS) THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP EXP_LOG th)]) THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_RATE_LOG_R] THEN
  REWRITE_TAC[int_of_num_th] THEN
  MP_TAC(SPEC `g:beal_rate` BEAL_RATE_BIG) THEN
  MP_TAC(SPECL [`g:beal_rate`; `&1:int`] BEAL_RATE_R_POS) THEN
  MP_TAC(SPECL [`g:beal_rate`; `&1:int`; `&1:int`] BEAL_RATE_R_ADD) THEN
  MP_TAC(SPECL [`g:beal_rate`; `&1 + &1:int`; `&10:int`]
    BEAL_RATE_R_MONOTONE) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  ABBREV_TAC `r = beal_rate_r g (&1)` THEN
  REPEAT DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `r * r:real` THEN
  ASM_SMT_TAC[REAL_LE_MUL2; LOG_POS; LOG_LT_X]);;

(* The static constraints are achievable, independently of the angle *)
let BEAL_WIDTH_EXISTS_SETUP = prove
 (`!(k:K ring) (D:num) e.
        number_field k /\ 1 < D /\ &0 < e
        ==> ?g0. !g. beal_rate_le g0 g
                     ==> !a. ?P. beal_width_setup k D P /\
                                 beal_width_setup_angle P = a /\
                                 beal_width_setup_static k D P g e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_LOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:beal_width_low`) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_LOW_BOUND_SIGNAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_WIDTH_EXISTS_SHAPES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `1 < D` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->bool` (X_CHOOSE_THEN `C:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WIDTH_LOW_FIN) THEN
  MP_TAC(ISPECL [`beal_width_low_m (L:beal_width_low)`;
                 `beal_width_low_iota (L:beal_width_low)`]
    UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  MP_TAC(ISPECL
   [`\sg:K->complex. norm(sg (beal_width_low_delta (k:K ring) L))`;
    `complex_embeddings (k:K ring)`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  DISCH_THEN(X_CHOOSE_TAC `E:real`) THEN
  MP_TAC(SPEC `b + M:num` BEAL_RATE_BIG_N) THEN
  MP_TAC(SPEC
   `abs E + abs(C + B) + abs(beal_width_start (k:K ring) v) +
    abs(log(&(CARD(ring_carrier(beal_width_res (k:K ring) v))))) +
    abs(&(extension_degree (subfield_generated (k:K ring) {},k) I) *
        log(&D))` BEAL_RATE_BIG_R) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_RATE_EVENTUALLY_AND) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN X_GEN_TAC `a:beal_angle` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `beal_rate_n g 10000000`) THEN
  REWRITE_TAC[BEAL_RATE_N_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:beal_width_shape` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `P:beal_width_setup =
      (a,beal_rate_n g 10000000 * b,(v:K->bool),(L:beal_width_low),
       (S:beal_width_shape))` THEN
  EXISTS_TAC `P:beal_width_setup` THEN
  SUBGOAL_THEN
   `beal_width_setup_angle (P:beal_width_setup) = a /\
    beal_width_setup_q P = beal_rate_n g 10000000 * b /\
    beal_width_setup_aux P = v /\
    beal_width_setup_l P = L /\
    beal_width_setup_s P = S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[BEAL_WIDTH_SETUP_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_width_setup (k:K ring) D P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_width_setup; LT_MULT; BEAL_RATE_N_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `beal_rate_r g (&1) <= beal_rate_r g (&10) /\
    beal_rate_r g (&1) <= beal_rate_r g (&100000000) /\
    &1 <= beal_rate_r g (&100000000)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_R_MONOTONE; BEAL_RATE_R_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_rate_n g 10000000 * b <= beal_rate_n g 100000000`
  ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `beal_rate_n g 10000000 * beal_rate_n g 1` THEN
    ASM_SMT_TAC[LE_MULT_LCANCEL; BEAL_RATE_N_ADD; BEAL_RATE_N_MONOTONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(beal_rate_n g 10000000 * b) <= beal_rate_r g (&100000000) /\
    C + B <= beal_rate_r g (&100000000) /\
    (!sg. sg IN complex_embeddings k
          ==> norm(sg (beal_width_low_delta (k:K ring) L)) <=
              beal_rate_r g (&100000000))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_RATE_CAST_N; REAL_OF_NUM_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `B:real`;
                 `C:real`; `e:real`] BEAL_WIDTH_SETUP_SHAPED) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`;
                 `beal_rate_r g (&100000000)`; `B:real`; `e:real`; `C:real`;
                 `beal_rate_r g (&10)`] BEAL_WIDTH_SETUP_TAME) THEN
  MP_TAC(ISPECL [`k:K ring`; `D:num`; `P:beal_width_setup`; `0`]
    BEAL_WIDTH_SETUP_WIDTH) THEN
  ASM_SIMP_TAC[BEAL_WIDTH_RATE_POW; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_width_setup_static] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
    ASM_SMT_TAC[LE_MULT_LCANCEL];
    ASM_SMT_TAC[];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

type_invention_error := false;;
