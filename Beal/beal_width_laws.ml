(* ========================================================================= *)
(* The vocabulary of the width argument: the slice of a packet on a product  *)
(* index, prices on tests, families of leaves that grow step by step with    *)
(* their packets, the properties beal_width_family_good of a family at a     *)
(* rate, and the laws beal_width_api required of a cold price on tests.      *)
(*                                                                           *)
(*   beal_packet_slice P l         the slice of the packet P at the letter l *)
(*   :beal_width_cost              prices on tests:                          *)
(*                                 beal_env->beal_wp_test->real, applied as  *)
(*                                 c A t                                     *)
(*   :beal_width_family            families: the tuple (q,angle,stage,leaf)  *)
(*                                 of type num#beal_angle#beal_packet_stage# *)
(*                                 (num->beal_packet_leaf); validity         *)
(*                                 beal_width_family k fam                   *)
(*   beal_width_family_q fam, beal_width_family_angle fam,                   *)
(*   beal_width_family_stage fam, beal_width_family_leaf fam n               *)
(*                                 the components of a family                *)
(*   beal_width_family_packet fam n                                          *)
(*                                 the packet of the leaves n a              *)
(*     BEAL_WIDTH_FAMILY_PACKET_ANGLE, _PACKET_STAGE, _PACKET_LEAF           *)
(*   beal_width_family_good k fam c g D e                                    *)
(*                                 the properties of a family at the rate g  *)
(*     BEAL_WIDTH_FAMILY_GOOD_Q_LO, _Q_HI, _ETA_EQ, _DVD_POW, _WIDTH_ZERO,   *)
(*     _WIDTH_EQ, _SHAPED, _TAME, _LAUNCH, _STEP                             *)
(*   beal_width_api k c            the laws required of a cold price c       *)
(*     BEAL_WIDTH_API_SLICE_RESERVE, _RESERVE, _EVENTUAL                     *)
(*                                                                           *)
(* THE TWO LAW PREDICATES. beal_width_api k c and                            *)
(* beal_width_family_good k fam c g D e are predicates ON ONE MODEL (a price *)
(* c; a family fam): each is the conjunction of its conditions, with one     *)
(* projection theorem per condition (the names above, in the order of the    *)
(* conjuncts), but for the first condition of beal_width_api (the law of     *)
(* the slices without reserve), which has none. Neither is a closed          *)
(* proposition, so no file proves it as a theorem without hypotheses, and    *)
(* nothing here proves it:                                                   *)
(* - beal_width_api k c is proved, for the cold price beal_wp_system_c C of  *)
(*   a pricing system C, by BEAL_WIDTH_OF_SATURATED                          *)
(*   (Beal/beal_width_result.ml); it is a condition of beal_cal_tree_run     *)
(*   (Beal/beal_calibration_tree_definitions.ml: BEAL_CAL_TREE_RUN_WIDTH)    *)
(*   and a hypothesis of BEAL_CAL_TREE_SELECTION and BEAL_CAL_TREE_CALIBRATE *)
(*   (Beal/beal_calibration_tree_select.ml).                                 *)
(* - beal_width_family_good is proved by BEAL_WIDTH_GOOD                     *)
(*   (Beal/beal_width_reduction.ml), which BEAL_WIDTH_PRICING_EVENTUAL uses  *)
(*   to give the condition BEAL_WIDTH_API_EVENTUAL of beal_width_api; it is  *)
(*   a condition of beal_cal_tree_run (BEAL_CAL_TREE_RUN_GOOD).              *)
(* The index sets inside the conditions (BEAL_WIDTH_FAMILY_GOOD_STEP: A; the *)
(* first condition of beal_width_api and BEAL_WIDTH_API_SLICE_RESERVE: A, L; *)
(* BEAL_WIDTH_API_RESERVE: A) are finite sets of idx, and the typing of the  *)
(* bound variables is a hypothesis of the condition: FINITE A, FINITE L,     *)
(* beal_packet k q (ixprod A L) P, beal_wp_test k (beal_packet_env A P)      *)
(* base, the slots of ss a for a IN A, the integrality of B on A; in         *)
(* BEAL_WIDTH_API_EVENTUAL the validity of the family stands beside          *)
(* beal_width_family_good.                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K is the TYPE of the field, k:K ring (as Beal/beal_packet.ml); the      *)
(*   predicates do not contain number_field k: a statement that needs it     *)
(*   has it as a hypothesis.                                                 *)
(* - A price on tests is c:beal_env->beal_wp_test->real, applied as c A t    *)
(*   to an environment A and a test t (it is also the type                   *)
(*   beal_wp_test_price of Beal/beal_window_price_test_price.ml, so that     *)
(*   for a test price C the laws are beal_width_api k C). Only the values at *)
(*   finite nonempty carriers and valid tests are meaningful; every use of   *)
(*   c in this file is at the environment of a packet over a finite index    *)
(*   set (BEAL_PACKET_ENV_FINITE) and at tests that are valid for all        *)
(*   arguments (BEAL_PACKET_MARKERS, BEAL_PACKET_TAPS, BEAL_WP_TEST_ADD).    *)
(* - A family is a TUPLE with a validity predicate, as a packet              *)
(*   (Beal/beal_packet.ml); Beal/beal_width_setup.ml builds one as an        *)
(*   explicit tuple (BEAL_WIDTH_FAMILY_TUPLE). The variable of a family is   *)
(*   fam (F is the HOL constant for falsity).                                *)
(* - beal_packet_slice and beal_width_family_packet are explicit triples     *)
(*   (BEAL_PACKET_TUPLE): beal_packet_slice P l has the leaves               *)
(*   \a. beal_packet_leaf P (ixpair a l) (the product of the index sets A    *)
(*   and L is ixprod A L, the pair (a,l) is ixpair a l);                     *)
(*   beal_width_family_packet fam n has the leaves                           *)
(*   \a. beal_width_family_leaf fam (n a), n:idx->num.                       *)
(* - The index set with one element is {ixunit} (launch).                    *)
(* - Matrices over O_K on an index set A are B:idx->idx->K, not normalized   *)
(*   (as the argument B of beal_packet_taps), integral on A by hypothesis:   *)
(*   !a a'. a IN A /\ a' IN A ==> B a a' IN ring_carrier                     *)
(*   (ring_of_integers k). The unit matrix is the term                       *)
(*     \a a'. if a = a' then ring_1 O else ring_0 O                          *)
(*   (O = ring_of_integers k; the form of RING_DET_I), and the Kronecker     *)
(*   product of B with the unit matrix, on ixprod A L, is written out:       *)
(*     \x y. ring_mul O (B (ixfst x) (ixfst y))                              *)
(*                      (if ixsnd x = ixsnd y then ring_1 O else ring_0 O).  *)
(*   A statement that has another HOL term for the same matrix (another form *)
(*   of the unit matrix, a constant for the Kronecker product) passes to     *)
(*   these terms because the taps depend on the entries on the index set     *)
(*   only.                                                                   *)
(* - That a matrix B over O_K on A is a unit is                              *)
(*     ring_unit O (ring_det O A B)                                          *)
(*   (the convention of Beal/beal_degree_singular_values.ml for GL; ring_det *)
(*   depends on the entries on A only and is ring_1 O for A = {}, so that    *)
(*   every matrix on the empty index set is a unit).                         *)
(* - That D divides delta^j in O_K is ring_divides O (ring_of_num O D)       *)
(*   (ring_pow O delta j).                                                   *)
(* - The powers of a rate g are beal_rate_n g j and beal_rate_r g (&j) or    *)
(*   (-- &j), with an integer argument; eventually in g is                   *)
(*   ?g0. !g. beal_rate_le g0 g ==> ... (Beal/beal_rate.ml).                 *)
(* - The degree of K over Q is extension_degree (subfield_generated k {},k)  *)
(*   I; the sums over A and L are sum A, sum L; the sum of two tests is      *)
(*   beal_wp_test_add; the last argument m of beal_packet_taps is written    *)
(*   out also where it is 0.                                                 *)
(* - Logarithms. The logarithm of D in beal_width_family_good                *)
(*   (BEAL_WIDTH_FAMILY_GOOD_WIDTH_EQ, _STEP) is lib_rlog (&D): D is a       *)
(*   parameter of the predicate without positivity (for 0 < D it is log:     *)
(*   LIB_RLOG_POS, LIB_RLOG_NUM). The logarithm of m in                      *)
(*   BEAL_WIDTH_API_RESERVE is log (&m) under the hypothesis ~(m = 0) of the *)
(*   condition. The widths are those of Beal/beal_packet.ml (meaningful for  *)
(*   valid leaves). CARD A has FINITE A. A = {} and L = {} are admitted.     *)
(* - beal_width_family_good does not contain the validity of the family:     *)
(*   statements have beal_width_family k fam beside it, and the condition    *)
(*   BEAL_WIDTH_API_EVENTUAL of beal_width_api gives both.                   *)
(* Lemmas: the components of the tuples (BEAL_PACKET_SLICE_CLAUSES,          *)
(* BEAL_WIDTH_FAMILY_CLAUSES, BEAL_WIDTH_FAMILY_TUPLE,                       *)
(* BEAL_WIDTH_FAMILY_LEAF); the typing of the two packets                    *)
(* (BEAL_PACKET_SLICE, BEAL_WIDTH_FAMILY_PACKET) and the slice of the packet *)
(* of a family (BEAL_WIDTH_FAMILY_PACKET_SLICE); the 13 projections of the   *)
(* two law predicates.                                                       *)
(* Inputs: Beal/beal_packet.ml (packets, markers, taps; with it the tests of *)
(* Beal/beal_window_price_test.ml and Beal/beal_angle.ml), Beal/beal_rate.ml *)
(* (:beal_rate, beal_rate_r, beal_rate_n, beal_rate_le); from the library    *)
(* ring_det (Library/ring_det.ml), ring_unit, ring_divides, lib_rlog,        *)
(* ixprod, ixpair, ixfst, ixsnd, ixunit (Tensor/tr_basic.ml).                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 37 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_packet.ml";;
needs "Beal/beal_rate.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The slice: the packet on A at the letter l of a packet on ixprod A L.     *)
(* ------------------------------------------------------------------------- *)

let beal_packet_slice = new_definition
 `beal_packet_slice (P:beal_packet) (l:idx) =
    ((beal_packet_angle P,beal_packet_stage P,
      (\a. beal_packet_leaf P (ixpair a l))):beal_packet)`;;

(* The components of a slice *)
let BEAL_PACKET_SLICE_CLAUSES = prove
 (`!(P:beal_packet) l.
        beal_packet_angle (beal_packet_slice P l) = beal_packet_angle P /\
        beal_packet_stage (beal_packet_slice P l) = beal_packet_stage P /\
        (!a. beal_packet_leaf (beal_packet_slice P l) a =
             beal_packet_leaf P (ixpair a l))`,
  REWRITE_TAC[beal_packet_slice; BEAL_PACKET_CLAUSES]);;

(* The slice is a packet on A *)
let BEAL_PACKET_SLICE = prove
 (`!(k:K ring) q A L P l.
        beal_packet k q (ixprod A L) P /\ l IN L
        ==> beal_packet k q A (beal_packet_slice P l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_packet; BEAL_PACKET_SLICE_CLAUSES; ixprod; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Prices on tests over K.                                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_width_cost",`:beal_env->beal_wp_test->real`);;

(* ------------------------------------------------------------------------- *)
(* Families: data, growing the leaf alphabet step by step; the tuple         *)
(* (q,angle,stage,leaf).                                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_width_family",
 `:num#beal_angle#beal_packet_stage#(num->beal_packet_leaf)`);;

let beal_width_family_q = new_definition
 `beal_width_family_q (fam:beal_width_family) = FST fam`;;

let beal_width_family_angle = new_definition
 `beal_width_family_angle (fam:beal_width_family) = FST(SND fam)`;;

let beal_width_family_stage = new_definition
 `beal_width_family_stage (fam:beal_width_family) = FST(SND(SND fam))`;;

let beal_width_family_leaf = new_definition
 `beal_width_family_leaf (fam:beal_width_family) = SND(SND(SND fam))`;;

(* The validity of a family: the typing of stage and leaf *)
let beal_width_family = new_definition
 `beal_width_family (k:K ring) (fam:beal_width_family) <=>
    beal_packet_is_stage k (beal_width_family_q fam)
                           (beal_width_family_stage fam) /\
    (!n. beal_packet_is_leaf k (beal_width_family_q fam)
                               (beal_width_family_leaf fam n))`;;

(* The components of an explicit family *)
let BEAL_WIDTH_FAMILY_CLAUSES = prove
 (`!q g (S:beal_packet_stage) lf.
        beal_width_family_q (q,g,S,lf) = q /\
        beal_width_family_angle (q,g,S,lf) = g /\
        beal_width_family_stage (q,g,S,lf) = S /\
        beal_width_family_leaf (q,g,S,lf) = lf`,
  REWRITE_TAC[beal_width_family_q; beal_width_family_angle;
              beal_width_family_stage; beal_width_family_leaf]);;

(* The validity of an explicit family *)
let BEAL_WIDTH_FAMILY_TUPLE = prove
 (`!(k:K ring) q g S lf.
        beal_width_family k (q,g,S,lf) <=>
        beal_packet_is_stage k q S /\ (!n. beal_packet_is_leaf k q (lf n))`,
  REWRITE_TAC[beal_width_family; BEAL_WIDTH_FAMILY_CLAUSES]);;

(* The typing of the component leaf *)
let BEAL_WIDTH_FAMILY_LEAF = prove
 (`!(k:K ring) fam n.
        beal_width_family k fam
        ==> beal_packet_is_leaf k (beal_width_family_q fam)
                                  (beal_width_family_leaf fam n)`,
  SIMP_TAC[beal_width_family]);;

(* ------------------------------------------------------------------------- *)
(* The packet of the leaves n a of a family.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_width_family_packet = new_definition
 `beal_width_family_packet (fam:beal_width_family) (n:idx->num) =
    ((beal_width_family_angle fam,beal_width_family_stage fam,
      (\a. beal_width_family_leaf fam (n a))):beal_packet)`;;

let BEAL_WIDTH_FAMILY_PACKET_ANGLE = prove
 (`!(fam:beal_width_family) n.
        beal_packet_angle (beal_width_family_packet fam n) =
        beal_width_family_angle fam`,
  REWRITE_TAC[beal_width_family_packet; BEAL_PACKET_CLAUSES]);;

let BEAL_WIDTH_FAMILY_PACKET_STAGE = prove
 (`!(fam:beal_width_family) n.
        beal_packet_stage (beal_width_family_packet fam n) =
        beal_width_family_stage fam`,
  REWRITE_TAC[beal_width_family_packet; BEAL_PACKET_CLAUSES]);;

let BEAL_WIDTH_FAMILY_PACKET_LEAF = prove
 (`!(fam:beal_width_family) n a.
        beal_packet_leaf (beal_width_family_packet fam n) a =
        beal_width_family_leaf fam (n a)`,
  REWRITE_TAC[beal_width_family_packet; BEAL_PACKET_CLAUSES]);;

(* The packet of a family is a packet on every index set *)
let BEAL_WIDTH_FAMILY_PACKET = prove
 (`!(k:K ring) fam A n.
        beal_width_family k fam
        ==> beal_packet k (beal_width_family_q fam) A
                        (beal_width_family_packet fam n)`,
  SIMP_TAC[beal_width_family; beal_width_family_packet; BEAL_PACKET_TUPLE]);;

(* The slice of the packet of a family *)
let BEAL_WIDTH_FAMILY_PACKET_SLICE = prove
 (`!(fam:beal_width_family) n l.
        beal_packet_slice (beal_width_family_packet fam n) l =
        beal_width_family_packet fam (\a. n (ixpair a l))`,
  REWRITE_TAC[beal_packet_slice; beal_width_family_packet;
              BEAL_PACKET_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* A good family: the properties required at the parameter g of the          *)
(* construction, for the cold price c, the width step log D and the shaping  *)
(* slack e (a conjunction; the conditions in their order:                    *)
(* BEAL_WIDTH_FAMILY_GOOD_Q_LO, _Q_HI, _ETA_EQ, _DVD_POW, _WIDTH_ZERO,       *)
(* _WIDTH_EQ, _SHAPED, _TAME, _LAUNCH, _STEP).                               *)
(* ------------------------------------------------------------------------- *)

let beal_width_family_good = new_definition
 `beal_width_family_good (k:K ring) (fam:beal_width_family)
                         (c:beal_width_cost) (g:beal_rate) (D:num) (e:real) <=>
    beal_rate_n g 10000000 <= beal_width_family_q fam /\
    beal_width_family_q fam <= beal_rate_n g 100000000 /\
    beal_angle_eta (beal_width_family_angle fam) =
    beal_rate_r g (-- &1000000000) /\
    (?j:num. ring_divides (ring_of_integers k)
               (ring_of_num (ring_of_integers k) D)
               (ring_pow (ring_of_integers k)
                  (beal_packet_stage_delta (beal_width_family_stage fam)) j)) /\
    beal_packet_leaf_width k (beal_width_family_q fam)
                           (beal_width_family_leaf fam 0) <=
    beal_rate_r g (&10) /\
    (!n. beal_packet_leaf_width k (beal_width_family_q fam)
                                (beal_width_family_leaf fam n) =
         beal_packet_leaf_width k (beal_width_family_q fam)
                                (beal_width_family_leaf fam 0) +
         &n * lib_rlog (&D)) /\
    (!n. beal_packet_leaf_shaped k (beal_width_family_q fam)
                                 (beal_width_family_leaf fam n) e) /\
    (!n. beal_packet_stage_tame k (beal_width_family_q fam)
                                (beal_width_family_stage fam)
                                (beal_width_family_leaf fam n)
                                (beal_rate_r g (&10))) /\
    (!n t. n <= beal_rate_n g 510000 /\ &0 <= t /\
           t <= beal_rate_r g (&12000)
           ==> beal_angle_omega (beal_width_family_angle fam) *
               &(beal_width_family_q fam) *
               (t * &2 *
                &(extension_degree (subfield_generated k {},k) I) *
                beal_packet_leaf_width k (beal_width_family_q fam)
                                       (beal_width_family_leaf fam n) -
                beal_rate_r g (-- &10000)) <=
               c (beal_packet_env {ixunit}
                    (beal_width_family_packet fam (\a. n)))
                 (beal_packet_taps k (beal_width_family_q fam) {ixunit}
                    (beal_width_family_packet fam (\a. n))
                    (\a a'. if a = a' then ring_1 (ring_of_integers k)
                            else ring_0 (ring_of_integers k))
                    (\a. t) 0)) /\
    (!A (n:idx->num) B ss top h.
        FINITE A /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k)) /\
        ring_unit (ring_of_integers k) (ring_det (ring_of_integers k) A B) /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        top <= beal_rate_r g (&500000) /\
        (!a. a IN A ==> h a <= beal_rate_r g (&500000))
        ==> c (beal_packet_env A (beal_width_family_packet fam n))
              (beal_wp_test_add
                 (beal_packet_markers k (beal_width_family_q fam) A
                    (beal_width_family_packet fam n) ss top)
                 (beal_packet_taps k (beal_width_family_q fam) A
                    (beal_width_family_packet fam n) B h 0)) +
            beal_angle_omega (beal_width_family_angle fam) *
            &(beal_width_family_q fam) * &(CARD A) *
            (beal_rate_r g (&500000) * &2 *
             &(extension_degree (subfield_generated k {},k) I) *
             lib_rlog (&D) -
             beal_rate_r g (-- &10000)) <=
            c (beal_packet_env A
                 (beal_width_family_packet fam (\a. n a + 1)))
              (beal_wp_test_add
                 (beal_wp_test_add
                    (beal_packet_markers k (beal_width_family_q fam) A
                       (beal_width_family_packet fam (\a. n a + 1)) ss top)
                    (beal_packet_taps k (beal_width_family_q fam) A
                       (beal_width_family_packet fam (\a. n a + 1)) B h 0))
                 (beal_packet_taps k (beal_width_family_q fam) A
                    (beal_width_family_packet fam (\a. n a + 1)) B
                    (\a. beal_rate_r g (&500000)) (D EXP 2))))`;;

(* ------------------------------------------------------------------------- *)
(* The conditions of a good family (projections of the conjunction).         *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_FAMILY_GOOD_Q_LO = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> beal_rate_n g 10000000 <= beal_width_family_q fam`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_Q_HI = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> beal_width_family_q fam <= beal_rate_n g 100000000`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_ETA_EQ = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> beal_angle_eta (beal_width_family_angle fam) =
            beal_rate_r g (-- &1000000000)`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_DVD_POW = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> ?j:num. ring_divides (ring_of_integers k)
                      (ring_of_num (ring_of_integers k) D)
                      (ring_pow (ring_of_integers k)
                         (beal_packet_stage_delta (beal_width_family_stage fam)) j)`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_WIDTH_ZERO = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> beal_packet_leaf_width k (beal_width_family_q fam)
                                   (beal_width_family_leaf fam 0) <=
            beal_rate_r g (&10)`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_WIDTH_EQ = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> !n. beal_packet_leaf_width k (beal_width_family_q fam)
                                       (beal_width_family_leaf fam n) =
                beal_packet_leaf_width k (beal_width_family_q fam)
                                       (beal_width_family_leaf fam 0) +
                &n * lib_rlog (&D)`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_SHAPED = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> !n. beal_packet_leaf_shaped k (beal_width_family_q fam)
                                        (beal_width_family_leaf fam n) e`,
  ASM_SMT_TAC[beal_width_family_good]);;

let BEAL_WIDTH_FAMILY_GOOD_TAME = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> !n. beal_packet_stage_tame k (beal_width_family_q fam)
                                       (beal_width_family_stage fam)
                                       (beal_width_family_leaf fam n)
                                       (beal_rate_r g (&10))`,
  ASM_SMT_TAC[beal_width_family_good]);;

(* Near-saturation for launch *)
let BEAL_WIDTH_FAMILY_GOOD_LAUNCH = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> !n t. n <= beal_rate_n g 510000 /\ &0 <= t /\
                  t <= beal_rate_r g (&12000)
                  ==> beal_angle_omega (beal_width_family_angle fam) *
                      &(beal_width_family_q fam) *
                      (t * &2 *
                       &(extension_degree (subfield_generated k {},k) I) *
                       beal_packet_leaf_width k (beal_width_family_q fam)
                                              (beal_width_family_leaf fam n) -
                       beal_rate_r g (-- &10000)) <=
                      c (beal_packet_env {ixunit}
                           (beal_width_family_packet fam (\a. n)))
                        (beal_packet_taps k (beal_width_family_q fam) {ixunit}
                           (beal_width_family_packet fam (\a. n))
                           (\a a'. if a = a' then ring_1 (ring_of_integers k)
                                   else ring_0 (ring_of_integers k))
                           (\a. t) 0)`,
  ASM_SMT_TAC[beal_width_family_good]);;

(* The width step (charge reserve at expanded width) *)
let BEAL_WIDTH_FAMILY_GOOD_STEP = prove
 (`!(k:K ring) fam c g D e.
        beal_width_family_good k fam c g D e
        ==> !A (n:idx->num) B ss top h.
               FINITE A /\
               (!a a'. a IN A /\ a' IN A
                       ==> B a a' IN ring_carrier (ring_of_integers k)) /\
               ring_unit (ring_of_integers k) (ring_det (ring_of_integers k) A B) /\
               (!a. a IN A ==> beal_packet_slots k (ss a)) /\
               top <= beal_rate_r g (&500000) /\
               (!a. a IN A ==> h a <= beal_rate_r g (&500000))
               ==> c (beal_packet_env A (beal_width_family_packet fam n))
                     (beal_wp_test_add
                        (beal_packet_markers k (beal_width_family_q fam) A
                           (beal_width_family_packet fam n) ss top)
                        (beal_packet_taps k (beal_width_family_q fam) A
                           (beal_width_family_packet fam n) B h 0)) +
                   beal_angle_omega (beal_width_family_angle fam) *
                   &(beal_width_family_q fam) * &(CARD A) *
                   (beal_rate_r g (&500000) * &2 *
                    &(extension_degree (subfield_generated k {},k) I) *
                    lib_rlog (&D) -
                    beal_rate_r g (-- &10000)) <=
                   c (beal_packet_env A
                        (beal_width_family_packet fam (\a. n a + 1)))
                     (beal_wp_test_add
                        (beal_wp_test_add
                           (beal_packet_markers k (beal_width_family_q fam) A
                              (beal_width_family_packet fam (\a. n a + 1)) ss top)
                           (beal_packet_taps k (beal_width_family_q fam) A
                              (beal_width_family_packet fam (\a. n a + 1)) B h 0))
                        (beal_packet_taps k (beal_width_family_q fam) A
                           (beal_width_family_packet fam (\a. n a + 1)) B
                           (\a. beal_rate_r g (&500000)) (D EXP 2)))`,
  ASM_SMT_TAC[beal_width_family_good]);;

(* ------------------------------------------------------------------------- *)
(* The laws required of cold prices on tests (a predicate on one price c: a  *)
(* conjunction; the conditions in their order: the law of the slices         *)
(* without reserve, BEAL_WIDTH_API_SLICE_RESERVE, _RESERVE, _EVENTUAL).      *)
(* ------------------------------------------------------------------------- *)

let beal_width_api = new_definition
 `beal_width_api (k:K ring) (c:beal_width_cost) <=>
    (!q A L P ss top B h.
        FINITE A /\ FINITE L /\ beal_packet k q (ixprod A L) P /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k))
        ==> c (beal_packet_env (ixprod A L) P)
              (beal_wp_test_add
                 (beal_packet_markers k q (ixprod A L) P
                    (\x. ss (ixfst x)) top)
                 (beal_packet_taps k q (ixprod A L) P
                    (\x y. ring_mul (ring_of_integers k)
                             (B (ixfst x) (ixfst y))
                             (if ixsnd x = ixsnd y
                              then ring_1 (ring_of_integers k)
                              else ring_0 (ring_of_integers k)))
                    (\x. h (ixfst x)) 0)) =
            sum L (\l. c (beal_packet_env A (beal_packet_slice P l))
                         (beal_wp_test_add
                            (beal_packet_markers k q A
                               (beal_packet_slice P l) ss top)
                            (beal_packet_taps k q A
                               (beal_packet_slice P l) B h 0)))) /\
    (!q A L P ss top B h H m.
        FINITE A /\ FINITE L /\ beal_packet k q (ixprod A L) P /\
        (!a. a IN A ==> beal_packet_slots k (ss a)) /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k))
        ==> c (beal_packet_env (ixprod A L) P)
              (beal_wp_test_add
                 (beal_wp_test_add
                    (beal_packet_markers k q (ixprod A L) P
                       (\x. ss (ixfst x)) top)
                    (beal_packet_taps k q (ixprod A L) P
                       (\x y. ring_mul (ring_of_integers k)
                                (B (ixfst x) (ixfst y))
                                (if ixsnd x = ixsnd y
                                 then ring_1 (ring_of_integers k)
                                 else ring_0 (ring_of_integers k)))
                       (\x. h (ixfst x)) 0))
                 (beal_packet_taps k q (ixprod A L) P
                    (\x y. ring_mul (ring_of_integers k)
                             (B (ixfst x) (ixfst y))
                             (if ixsnd x = ixsnd y
                              then ring_1 (ring_of_integers k)
                              else ring_0 (ring_of_integers k)))
                    (\x. H) m)) =
            sum L (\l. c (beal_packet_env A (beal_packet_slice P l))
                         (beal_wp_test_add
                            (beal_wp_test_add
                               (beal_packet_markers k q A
                                  (beal_packet_slice P l) ss top)
                               (beal_packet_taps k q A
                                  (beal_packet_slice P l) B h 0))
                            (beal_packet_taps k q A
                               (beal_packet_slice P l) B (\a. H) m)))) /\
    (!q A P base B h H m.
        FINITE A /\ beal_packet k q A P /\
        beal_wp_test k (beal_packet_env A P) base /\
        (!a a'. a IN A /\ a' IN A
                ==> B a a' IN ring_carrier (ring_of_integers k)) /\
        (!a. a IN A ==> h a <= H) /\ ~(m = 0)
        ==> c (beal_packet_env A P)
              (beal_wp_test_add
                 (beal_wp_test_add base (beal_packet_taps k q A P B h 0))
                 (beal_packet_taps k q A P B (\a. H) m)) <=
            c (beal_packet_env A P)
              (beal_wp_test_add base (beal_packet_taps k q A P B h 0)) +
            beal_angle_omega (beal_packet_angle P) * &q *
            sum A (\a. (H - h a) *
                       (&(extension_degree (subfield_generated k {},k) I) *
                        log (&m)))) /\
    (!D e. 1 < D /\ &0 < e
           ==> ?g0. !g. beal_rate_le g0 g
                        ==> ?fam. beal_width_family k fam /\
                                  beal_width_family_good k fam c g D e)`;;

(* ------------------------------------------------------------------------- *)
(* The conditions of beal_width_api after the first (projections of the      *)
(* conjunction).                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WIDTH_API_SLICE_RESERVE = prove
 (`!(k:K ring) c.
        beal_width_api k c
        ==> !q A L P ss top B h H m.
               FINITE A /\ FINITE L /\ beal_packet k q (ixprod A L) P /\
               (!a. a IN A ==> beal_packet_slots k (ss a)) /\
               (!a a'. a IN A /\ a' IN A
                       ==> B a a' IN ring_carrier (ring_of_integers k))
               ==> c (beal_packet_env (ixprod A L) P)
                     (beal_wp_test_add
                        (beal_wp_test_add
                           (beal_packet_markers k q (ixprod A L) P
                              (\x. ss (ixfst x)) top)
                           (beal_packet_taps k q (ixprod A L) P
                              (\x y. ring_mul (ring_of_integers k)
                                       (B (ixfst x) (ixfst y))
                                       (if ixsnd x = ixsnd y
                                        then ring_1 (ring_of_integers k)
                                        else ring_0 (ring_of_integers k)))
                              (\x. h (ixfst x)) 0))
                        (beal_packet_taps k q (ixprod A L) P
                           (\x y. ring_mul (ring_of_integers k)
                                    (B (ixfst x) (ixfst y))
                                    (if ixsnd x = ixsnd y
                                     then ring_1 (ring_of_integers k)
                                     else ring_0 (ring_of_integers k)))
                           (\x. H) m)) =
                   sum L (\l. c (beal_packet_env A (beal_packet_slice P l))
                                (beal_wp_test_add
                                   (beal_wp_test_add
                                      (beal_packet_markers k q A
                                         (beal_packet_slice P l) ss top)
                                      (beal_packet_taps k q A
                                         (beal_packet_slice P l) B h 0))
                                   (beal_packet_taps k q A
                                      (beal_packet_slice P l) B (\a. H) m)))`,
  ASM_SMT_TAC[beal_width_api]);;

let BEAL_WIDTH_API_RESERVE = prove
 (`!(k:K ring) c.
        beal_width_api k c
        ==> !q A P base B h H m.
               FINITE A /\ beal_packet k q A P /\
               beal_wp_test k (beal_packet_env A P) base /\
               (!a a'. a IN A /\ a' IN A
                       ==> B a a' IN ring_carrier (ring_of_integers k)) /\
               (!a. a IN A ==> h a <= H) /\ ~(m = 0)
               ==> c (beal_packet_env A P)
                     (beal_wp_test_add
                        (beal_wp_test_add base (beal_packet_taps k q A P B h 0))
                        (beal_packet_taps k q A P B (\a. H) m)) <=
                   c (beal_packet_env A P)
                     (beal_wp_test_add base (beal_packet_taps k q A P B h 0)) +
                   beal_angle_omega (beal_packet_angle P) * &q *
                   sum A (\a. (H - h a) *
                              (&(extension_degree (subfield_generated k {},k) I) *
                               log (&m)))`,
  ASM_SMT_TAC[beal_width_api]);;

let BEAL_WIDTH_API_EVENTUAL = prove
 (`!(k:K ring) c.
        beal_width_api k c
        ==> !D e. 1 < D /\ &0 < e
                  ==> ?g0. !g. beal_rate_le g0 g
                               ==> ?fam. beal_width_family k fam /\
                                         beal_width_family_good k fam c g D e`,
  ASM_SMT_TAC[beal_width_api]);;

type_invention_error := false;;
