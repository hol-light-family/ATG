(* ========================================================================= *)
(* Network application: splitting the transport error. The composed          *)
(* transport R i j = leg i j via of a network (abc_assembly_network_r) has   *)
(* nonzero determinant and small entries (ABC_ASSEMBLY_NETWORK_DET_NE,       *)
(* ABC_ASSEMBLY_NETWORK_SMALL); the common initial transport guarantees a    *)
(* small rank of its propagated errors even after stacking the labels        *)
(* (abc_cost_has_split), at all large primes (ABC_ASSEMBLY_NETWORK_SPLIT).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The composed transport is abc_assembly_network_r net i j, the           *)
(*   rmatrix_mul over integer_ring on the index set D of the network         *)
(*   (ABC/abc_assembly_network.ml).                                          *)
(* - The determinant is ring_det integer_ring D; the splitting is            *)
(*   abc_cost_has_split (ABC/abc_cost_tail_split.ml) over                    *)
(*   integer_mod_ring p, with label set labs, rows D CROSS V and columns     *)
(*   D CROSS B of the discrepancies (abc_transport_discrepancy of            *)
(*   ABC/abc_transport_core.ml), as in abc_transport_leaks.                  *)
(* - ABC_ASSEMBLY_SPLIT_OF_COMPOSITION: the masks are in a group             *)
(*   grp:G group, as in ABC/abc_transport_defs.ml; the index set and the     *)
(*   label set are FINITE sets D:I->bool and labs:L->bool; channels are      *)
(*   j < abc_scale_n sc. The typing of the packet system and of the mask     *)
(*   families is among the hypotheses:                                       *)
(*   abc_decoder_packet_sys (group_carrier grp) P, and the values of x, y,   *)
(*   z i j on D in group_carrier grp.                                        *)
(* - ABC_ASSEMBLY_NETWORK_SPLIT: labels are the set of                       *)
(*   i < abc_scale_big_n sc; the typing of P is the hypothesis               *)
(*   abc_decoder_packet_sys for the group abc_decoder_g s integer_ring.      *)
(* - Eventually for primes p is written ?N. !p. N <= p /\ prime p ==> ...    *)
(* - Lemma: ABC_ASSEMBLY_SPLIT_ALGEBRA (the splitting at one prime, for      *)
(*   arbitrary matrices over a ring, with the Kronecker products of          *)
(*   Tensor/tr_shared_kronecker_rank.ml).                                    *)
(* - Uses ABC_TRANSPORT_GOOD_DET_MUL of ABC/abc_transport_good.ml.           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_network.ml";;
needs "ABC/abc_cost_tail_split.ml";;
needs "ABC/abc_transport_good.ml";;
needs "Tensor/tr_matrix_approx_factor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The composed transport and its basic properties.                          *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_network_r = new_definition
 `abc_assembly_network_r (net:abc_assembly_network) (i:num) (j:num) =
    rmatrix_mul integer_ring (abc_assembly_network_d net)
      (abc_assembly_network_d net) (abc_assembly_network_d net)
      (abc_assembly_network_leg net i j) (abc_assembly_network_via net)`;;

let ABC_ASSEMBLY_NETWORK_DET_NE = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network) (i:num) (j:num).
        abc_assembly_network sc seed r q P net /\
        i < abc_scale_big_n sc /\ j < abc_scale_n sc
        ==> ~(ring_det integer_ring (abc_assembly_network_d net)
                (abc_assembly_network_r net i j) = &0)`,
  REPEAT GEN_TAC THEN
  ASM_SMT_TAC[abc_assembly_network; abc_transport_good; abc_assembly_network_r;
    ABC_TRANSPORT_GOOD_DET_MUL]);;

let ABC_ASSEMBLY_NETWORK_SMALL = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network) (TT:num) (i:num) (j:num) (y:num) (x:num).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_assembly_network sc seed r q P net /\
        abc_assembly_fits sc TT q /\
        i < abc_scale_big_n sc /\ j < abc_scale_n sc /\
        y IN abc_assembly_network_d net /\ x IN abc_assembly_network_d net
        ==> abs(real_of_int(abc_assembly_network_r net i j y x)) <=
            exp(abc_scale_zeta sc * (&TT * abc_seed_h seed i) /
                (&4 * &(abc_scale_n sc)))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_assembly_network sc seed r q P net` THEN
  REWRITE_TAC[abc_assembly_network; abc_transport_good] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[abc_assembly_network_r] THEN
  MATCH_MP_TAC ABC_TRANSPORT_ROW_COST_ENTRY_LE THEN
  MAP_EVERY EXISTS_TAC
   [`abc_assembly_network_d net`; `abc_assembly_network_d net`] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC ABC_TRANSPORT_ROW_COST_MONO `(((&q * abc_assembly_plan_far r i) *
    exp(abc_assembly_plan_hub r) + &0) + (&q * abc_assembly_plan_far r i) *
    exp(abc_assembly_plan_hub r)) + (&q * abc_assembly_plan_hub r) *
    exp(abc_assembly_plan_start r)` THEN
  ASM_SMT_TAC[ABC_TRANSPORT_ROW_COST_MUL; ABC_ASSEMBLY_PLAN_HEIGHT]);;

(* ------------------------------------------------------------------------- *)
(* Split the transport error of a composition with a common initial          *)
(* transport.                                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_SPLIT_ALGEBRA = prove
 (`!(r:A ring) (s:I->bool) (vv:V->bool) (bb:B->bool) (labs:L->bool) (n:num)
    (X:I->V->B->A) (Y:I->V->B->A) (Z:L->num->I->V->B->A)
    (Rv:I->I->A) (Sl:L->num->I->I->A) l k.
        FINITE s /\ FINITE vv /\ FINITE bb /\
        (!i j. i IN s /\ j IN s ==> Rv i j IN ring_carrier r) /\
        (!a b c d. a IN labs /\ b < n /\ c IN s /\ d IN s
                   ==> Sl a b c d IN ring_carrier r) /\
        (!i v c. i IN s /\ v IN vv /\ c IN bb
                 ==> X i v c IN ring_carrier r /\ Y i v c IN ring_carrier r) /\
        (!a b i v c. a IN labs /\ b < n /\ i IN s /\ v IN vv /\ c IN bb
                     ==> Z a b i v c IN ring_carrier r) /\
        tr_matrix_approx_low_rank r (s CROSS vv) (s CROSS bb) l
          (abc_transport_discrepancy r X Y Rv) /\
        (!a b. a IN labs /\ b < n
               ==> tr_matrix_approx_low_rank r (s CROSS vv) (s CROSS bb) k
                     (abc_transport_discrepancy r Y (Z a b) (Sl a b)))
        ==> !j. j < n
                ==> ?E E'.
                      (!i u w. i IN labs /\ u IN s CROSS vv /\ w IN s CROSS bb
                               ==> E i u w IN ring_carrier r /\
                                   E' i u w IN ring_carrier r /\
                                   abc_transport_discrepancy r X (Z i j)
                                     (rmatrix_mul r s s s (Sl i j) Rv) u w =
                                   ring_add r (E i u w) (E' i u w)) /\
                      tr_matrix_approx_low_rank r (labs CROSS (s CROSS vv))
                        (s CROSS bb) l (abc_cost_vcat E) /\
                      (!i. i IN labs
                           ==> tr_matrix_approx_low_rank r (s CROSS vv)
                                 (s CROSS bb) k (E' i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. i IN labs
         ==> tr_matrix_kronecker (r:A ring) (s:I->bool) s (vv:V->bool) vv
               ((Sl:L->num->I->I->A) i j) (rmatrix_1 r vv) IN
             rmatrix r (s CROSS vv) (s CROSS vv)) /\
    tr_matrix_kronecker (r:A ring) (s:I->bool) s (bb:B->bool) bb
      (Rv:I->I->A) (rmatrix_1 r bb) IN rmatrix r (s CROSS bb) (s CROSS bb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MATRIX_KRONECKER_IN_RMATRIX; RMATRIX_ENTRY; RMATRIX_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:L. rmatrix_mul (r:A ring) ((s:I->bool) CROSS (vv:V->bool))
            ((s:I->bool) CROSS (vv:V->bool)) ((s:I->bool) CROSS (bb:B->bool))
            (tr_matrix_kronecker r s s vv vv ((Sl:L->num->I->I->A) i j)
               (rmatrix_1 r vv))
            (abc_transport_discrepancy r (X:I->V->B->A) (Y:I->V->B->A)
               (Rv:I->I->A))` THEN
  EXISTS_TAC
   `\i:L. rmatrix_mul (r:A ring) ((s:I->bool) CROSS (vv:V->bool))
            ((s:I->bool) CROSS (bb:B->bool)) ((s:I->bool) CROSS (bb:B->bool))
            (abc_transport_discrepancy r (Y:I->V->B->A)
               ((Z:L->num->I->V->B->A) i j) ((Sl:L->num->I->I->A) i j))
            (tr_matrix_kronecker r s s bb bb (Rv:I->I->A) (rmatrix_1 r bb))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RMATRIX_ENTRY THEN ASM_MESON_TAC[RMATRIX_MUL];
      MATCH_MP_TAC RMATRIX_ENTRY THEN ASM_MESON_TAC[RMATRIX_MUL];
      MP_TAC(ISPECL [`r:A ring`; `s:I->bool`; `vv:V->bool`; `bb:B->bool`;
                     `X:I->V->B->A`; `Y:I->V->B->A`;
                     `(Z:L->num->I->V->B->A) i j`; `Rv:I->I->A`;
                     `(Sl:L->num->I->I->A) i j`]
        ABC_TRANSPORT_DISCREPANCY_MUL) THEN
      ASM_SMT_TAC[RMATRIX_ADD_COMPONENT]];
    MP_TAC(ISPECL
     [`r:A ring`; `(labs:L->bool) CROSS ((s:I->bool) CROSS (vv:V->bool))`;
      `(s:I->bool) CROSS (vv:V->bool)`; `(s:I->bool) CROSS (bb:B->bool)`;
      `l:real`;
      `RESTRICTION ((labs:L->bool) CROSS ((s:I->bool) CROSS (vv:V->bool)))
        (\ic. RESTRICTION ((s:I->bool) CROSS (vv:V->bool))
          (\d. tr_matrix_kronecker (r:A ring) s s vv vv
                 ((Sl:L->num->I->I->A) (FST ic) j) (rmatrix_1 r vv)
                 (SND ic) d))`;
      `abc_transport_discrepancy (r:A ring) (X:I->V->B->A) (Y:I->V->B->A)
         (Rv:I->I->A)`] TR_MATRIX_APPROX_LOW_RANK_MUL_LEFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; RMATRIX_RESTRICTION; FORALL_PAIR_THM;
                   IN_CROSS] THEN
      ASM_SMT_TAC[RMATRIX_ENTRY; IN_CROSS];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; ABC_COST_VCAT_APPLY] THEN
    MAP_EVERY X_GEN_TAC [`i:L`; `c:I`; `v:V`; `c1:I`; `b1:B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[rmatrix_mul; RESTRICTION; IN_CROSS] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[TR_MATRIX_APPROX_LOW_RANK_MUL_RIGHT; FINITE_CROSS]]);;

let ABC_ASSEMBLY_SPLIT_OF_COMPOSITION = prove
 (`!(sc:real#num) (grp:G group)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#(G->idx->idx->int))
    (D:I->bool) (labs:L->bool) (x:I->G) (y:I->G) (z:L->num->I->G)
    (via:I->I->int) (leg:L->num->I->I->int) (h:real) (h':L->num->real).
        FINITE D /\ FINITE labs /\
        abc_decoder_packet_sys (group_carrier grp) P /\
        (!k. k IN D ==> x k IN group_carrier grp /\ y k IN group_carrier grp) /\
        (!i j k. i IN labs /\ j < abc_scale_n sc /\ k IN D
                 ==> z i j k IN group_carrier grp) /\
        abc_transport_good grp P D x y via h
          (exp(--abc_scale_lam sc * abc_scale_b sc)) /\
        (!i j. i IN labs /\ j < abc_scale_n sc
               ==> abc_transport_good grp P D y (z i j) (leg i j) (h' i j)
                     (exp(--abc_scale_kappa sc * abc_scale_b sc)))
        ==> ?N. !p. N <= p /\ prime p
                    ==> abc_cost_has_split (integer_mod_ring p) labs
                          (D CROSS abc_decoder_packet_v (P p))
                          (D CROSS abc_decoder_packet_b (P p))
                          (abc_scale_n sc) (abc_scale_lam sc)
                          (abc_scale_kappa sc) (abc_scale_b sc)
                          (\i j. abc_transport_discrepancy
                                   (integer_mod_ring p)
                                   (\k. abc_decoder_packet_f (P p) (x k))
                                   (\k. abc_decoder_packet_f (P p) (z i j k))
                                   (abc_transport_red p
                                      (rmatrix_mul integer_ring D D D
                                         (leg i j) via)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    ABC_TRANSPORT_GOOD_EVENTUALLY_LEAKS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "main")) THEN
  SUBGOAL_THEN
   `?N. !p. N <= p
            ==> !ij. ij IN (labs:L->bool) CROSS {j:num | j < abc_scale_n sc}
                     ==> prime p
                         ==> abc_transport_leaks p (P p) D y
                               ((z:L->num->I->G) (FST ij) (SND ij))
                               ((leg:L->num->I->I->int) (FST ij) (SND ij))
                               (exp(--abc_scale_kappa sc * abc_scale_b sc))`
  (X_CHOOSE_THEN `M:num` (LABEL_TAC "legs")) THENL
   [MATCH_MP_TAC FINITE_EVENTUALLY_FORALL THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
                 IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABC_TRANSPORT_GOOD_EVENTUALLY_LEAKS];
    ALL_TAC] THEN
  EXISTS_TAC `MAX N0 M` THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= p <=> a <= p /\ b <= p`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "legs" (MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                  abc_transport_leaks] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `abc_decoder_packet_sys (group_carrier(grp:G group)) P` THEN
  REWRITE_TAC[abc_decoder_packet_sys] THEN
  DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[abc_decoder_packet] THEN
  STRIP_TAC THEN REWRITE_TAC[abc_cost_has_split] THEN
  REMOVE_THEN "main" (MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[abc_transport_leaks] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`labs:L->bool`; `abc_scale_n sc`;
    `\a b k. abc_decoder_packet_f
               ((P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                   (G->idx->idx->int)) p) ((z:L->num->I->G) a b k)`;
    `\a b. abc_transport_red p ((leg:L->num->I->I->int) a b)`;
    `(exp(--abc_scale_kappa sc * abc_scale_b sc) * &(CARD(D:I->bool))) *
     &(CARD(abc_decoder_packet_b
              ((P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
                  (G->idx->idx->int)) p)))`] o
   MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h /\ i ==> j <=>
     h ==> a /\ b /\ c /\ d /\ e /\ f /\ g /\ i ==> j`]
    ABC_ASSEMBLY_SPLIT_ALGEBRA)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_TRANSPORT_RED_APPLY; INTEGER_MOD_RING_CARRIER_REM;
     RMATRIX_ENTRY];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_CROSS; GSYM REAL_OF_NUM_MUL; REAL_MUL_ASSOC; FORALL_PAIR_THM;
    IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:L`; `c:I`; `v:idx`; `c':I`; `b:idx`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:L`; `(c:I),(v:idx)`; `(c':I),(b:idx)`]) THEN
  ASM_SMT_TAC[IN_CROSS; ABC_TRANSPORT_DISCREPANCY_APPLY;
    ABC_TRANSPORT_RED_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Eventual splitting of the transport errors of a network.                  *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_NETWORK_SPLIT = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_decoder_packet_sys
          (group_carrier(abc_decoder_g (abc_seed_s seed) integer_ring)) P /\
        abc_assembly_network sc seed r q P net
        ==> ?N. !p. N <= p /\ prime p
                ==> abc_cost_has_split (integer_mod_ring p)
                      {i | i < abc_scale_big_n sc}
                      (abc_assembly_network_d net CROSS
                       abc_decoder_packet_v (P p))
                      (abc_assembly_network_d net CROSS
                       abc_decoder_packet_b (P p))
                      (abc_scale_n sc) (abc_scale_lam sc)
                      (abc_scale_kappa sc) (abc_scale_b sc)
                      (\i j. abc_transport_discrepancy (integer_mod_ring p)
                               (\k. abc_decoder_packet_f (P p)
                                      (abc_assembly_network_minus net k))
                               (\k. abc_decoder_packet_f (P p)
                                      (group_mul
                                        (abc_decoder_g (abc_seed_s seed)
                                                       integer_ring)
                                        (abc_assembly_network_plus net k)
                                        (abc_decoder_central integer_ring
                                           (abc_seed_s seed)
                                           (abc_assembly_plan_y seed r i j))))
                               (abc_transport_red p
                                  (abc_assembly_network_r net i j)))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `abc_assembly_network sc seed r q P net` THEN
  REWRITE_TAC[abc_assembly_network; abc_transport_even_fibers] THEN
  STRIP_TAC THEN
  REWRITE_TAC[abc_assembly_network_r] THEN
  MATCH_MP_TAC ABC_ASSEMBLY_SPLIT_OF_COMPOSITION THEN
  MAP_EVERY EXISTS_TAC
   [`abc_decoder_g (abc_seed_s seed) integer_ring`;
    `abc_assembly_network_plus net`;
    `(&q * abc_assembly_plan_hub r) * exp(abc_assembly_plan_start r)`;
    `\i:num. \j:num.
       ((&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r) +
        &0) +
       (&q * abc_assembly_plan_far r i) * exp(abc_assembly_plan_hub r)`] THEN
  ASM_SIMP_TAC[ETA_AX; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[ABC_TRANSPORT_BOX_SUBSET; GROUP_MUL;
    ABC_DECODER_CENTRAL_IN; INTEGER_RING; ABC_SEED_S_POS]);;
