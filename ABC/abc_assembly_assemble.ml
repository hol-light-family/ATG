(* ========================================================================= *)
(* Proof of Assembly: the signs, polarization, decoding and transport        *)
(* interfaces combine to the assembly specification                          *)
(* (ABC_ASSEMBLY_ASSEMBLY). The size thresholds for packets and transport    *)
(* matrices are chosen before the probes, hence before the prime.            *)
(* ABC_FINITE_OBSTRUCTION: assembly and the incompatibility                  *)
(* ABC_COST_NO_TRANSPORT give the finite obstruction.                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The transport data of ABC/abc_cost_data.ml have formats D, Minus, Plus  *)
(*   that are sets of idx, while networks index by numbers and masks are     *)
(*   group elements (matrices num->num->int). The data of a network (D its   *)
(*   index set, Minus and Plus the boxes at the scales start and hub) are    *)
(*   abc_assembly_assemble_data seed r net d, which codes: a number n as     *)
(*   Ixn n (inverse abc_assembly_assemble_index), and a mask g as            *)
(*   abc_assembly_assemble_mask_code s g, the ixfun of its root entries      *)
(*   (injective on the group, by ABC_DECODER_ENTRY_EXT); the mask with a     *)
(*   given code in a box is abc_assembly_assemble_mask_of s L m. That these  *)
(*   are transport data (abc_cost_data) is ABC_ASSEMBLY_ASSEMBLE_DATA.       *)
(* - Lemmas: ABC_ASSEMBLY_ASSEMBLE_EVENTUAL_BOUND, _LOG_BOUND, _TALL (the    *)
(*   heights) and _DECODABLE (residue evidence at arbitrarily large primes). *)
(*   The logarithm of T or of a cardinal (all positive where used) is log.   *)
(* - The assembly specification over all number fields has no constant of    *)
(*   its own: it is the statement of ABC_ASSEMBLY_ASSEMBLY, polymorphic in   *)
(*   the type A of the field (encoding: the head of                          *)
(*   ABC/abc_assembly_spec.ml). The incompatibility over all number fields   *)
(*   is likewise the statement of ABC_COST_NO_TRANSPORT                      *)
(*   (ABC/abc_cost_main.ml, which this file therefore also needs).           *)
(*   ABC_FINITE_OBSTRUCTION has neither as a hypothesis: its proof takes     *)
(*   both theorems at A = complex, the type of the number fields of the      *)
(*   finite obstruction (ABC/abc_obstruction.ml). The finite obstruction has *)
(*   no constant of its own either: it is the statement of                   *)
(*   ABC_FINITE_OBSTRUCTION (encoding of the number fields: the head of      *)
(*   ABC/abc_obstruction.ml).                                                *)
(* - ABC_ASSEMBLY_ASSEMBLY has no hypothesis for the interfaces. The         *)
(*   existence of networks is the theorem ABC_ASSEMBLY_NETWORKS_EXIST of     *)
(*   ABC/abc_assembly_network_proof.ml, cited in the proof (this file needs  *)
(*   that file). The polar statement enters through                          *)
(*   ABC_ASSEMBLY_MASKED_DECODE (ABC/abc_assembly_decode.ml), whose proof    *)
(*   cites ABC_POLAR_POLAR. The decoder is the theorem ABC_DECODER_DECODER   *)
(*   of ABC/abc_decoder_robust.ml, cited in the proof of                     *)
(*   ABC_ASSEMBLY_ASSEMBLY at the universes of idx, num, idx, idx, idx (this *)
(*   file needs that file). The signs statement enters through               *)
(*   ABC_ASSEMBLY_PLAN_EXISTS (ABC/abc_assembly_setup.ml), whose proof cites *)
(*   ABC_POLAR_SIGNS. Of the box theorems only ABC_TRANSPORT_BOX_LOG_CARD of *)
(*   ABC/abc_transport_box_main.ml is used here (in the transfer             *)
(*   ABC_ASSEMBLY_ASSEMBLE_LOG_CARD), so this file also needs that file.     *)
(* - Lemmas for the coding: ABC_ASSEMBLY_ASSEMBLE_INDEX, _MASK_CODE_INJ,     *)
(*   _MASK_OF, _MASK_OF_IN, _INDEX_BIJ (_BOX_IN, a member of a box lies in   *)
(*   the group, stands in ABC/abc_transport_box_spec.ml), and the transfers  *)
(*   _EVEN_FIBERS, _SPLIT_TRANSFER, _LOG_CARD along the codings.             *)
(* - Uses ABC_TRANSPORT_GOOD_DET_REINDEX of ABC/abc_transport_good.ml.       *)
(* - Also needs ABC/abc_decoder_group.ml (ABC_DECODER_ENTRY_EXT).            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_assembly_spec.ml";;
needs "ABC/abc_assembly_network.ml";;
needs "ABC/abc_decoder_spec.ml";;
needs "ABC/abc_assembly_split.ml";;
needs "ABC/abc_assembly_decode.ml";;
needs "ABC/abc_decoder_group.ml";;
needs "ABC/abc_transport_box_main.ml";;
needs "ABC/abc_decoder_robust.ml";;
needs "ABC/abc_assembly_network_proof.ml";;
needs "ABC/abc_cost_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Heights.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ASSEMBLE_EVENTUAL_BOUND = prove
 (`!(h0:real) (u:num) (v:num).
        ?N. !TT:num. N <= TT
            ==> abs h0 * (&1 + &u * log(&TT) + &u * log(&TT) +
                          &v * log(&TT)) <= &TT`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `b = abs h0` THEN
  ABBREV_TAC `c = abs h0 * (&2 * &u + &v)` THEN
  SUBGOAL_THEN `&0 <= b /\ &0 <= c` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `&16 * c pow 2 + &2 * b + &1` REAL_ARCH_SIMPLE) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `TT:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&16 * c pow 2 + &2 * b + &1 <= &TT` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&N` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &TT` ASSUME_TAC THENL
   [MP_TAC(SPEC `c:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `b * (&1 + &u * log(&TT) + &u * log(&TT) + &v * log(&TT)) =
    b + c * log(&TT)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "c"] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  ABBREV_TAC `w = sqrt(&TT)` THEN
  SUBGOAL_THEN `&0 < w /\ w pow 2 = &TT` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&TT) <= &2 * w` ASSUME_TAC THENL
   [SUBGOAL_THEN `log(&TT) = &2 * log w` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN ASM_SIMP_TAC[LOG_SQRT] THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `w - &1` LOG_LE_STRONG) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * c <= w` ASSUME_TAC THENL
   [ASM_SMT_TAC[POW_2_SQRT; REAL_LE_MUL; SQRT_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `c * log(&TT) <= c * (&2 * w)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * c) * w <= w * w` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let ABC_ASSEMBLY_ASSEMBLE_LOG_BOUND = prove
 (`!(m:num) (TT:num) (e:num).
        0 < m /\ m <= TT EXP e ==> log(&m) <= &e * log(&TT)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `TT = 0` THENL
   [ASM_SMT_TAC[EXP_ZERO; LOG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &TT` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM LOG_POW] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_POW; REAL_OF_NUM_LE]);;

let ABC_ASSEMBLY_ASSEMBLE_TALL = prove
 (`!(h0:real) (u:num) (v:num).
        ?N. !TT:num. N <= TT
            ==> !(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data).
                  abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
                  CARD(abc_loose_probe_data_row
                         (abc_cost_data_to_loose_probe_data d)) <= TT EXP u /\
                  CARD(abc_loose_probe_data_col
                         (abc_cost_data_to_loose_probe_data d)) <= TT EXP u /\
                  CARD(abc_cost_data_d d) <= TT EXP v /\
                  (!i. i < abc_scale_big_n sc
                       ==> &TT <= abc_loose_probe_data_h
                                    (abc_cost_data_to_loose_probe_data d) i)
                  ==> abc_cost_data_tall {i | i < abc_scale_big_n sc} d h0`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_TAC `N:num`
   (SPEC_ALL ABC_ASSEMBLY_ASSEMBLE_EVENTUAL_BOUND) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `TT:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[abc_cost_data_tall; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ABBREV_TAC `ro = CARD(abc_loose_probe_data_row
                          (abc_cost_data_to_loose_probe_data
                             (d:(A,num)abc_cost_data)))` THEN
  ABBREV_TAC `co = CARD(abc_loose_probe_data_col
                          (abc_cost_data_to_loose_probe_data
                             (d:(A,num)abc_cost_data)))` THEN
  ABBREV_TAC `dd = CARD(abc_cost_data_d (d:(A,num)abc_cost_data))` THEN
  TRANS_TAC REAL_LE_TRANS `&TT` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs h0 * (&1 + &u * log(&TT) + &u * log(&TT) + &v * log(&TT))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs h0 * (&1 + log(&ro) + log(&co) + log(&dd))` THEN ASM_SMT_TAC[REAL_LE_LMUL;
     ABC_ASSEMBLY_ASSEMBLE_LOG_BOUND; LOG_POS; abc_cost_data;
       abc_loose_probe_data; CARD_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Coding network indices and masks into idx.                                *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_assemble_index = new_definition
 `abc_assembly_assemble_index (x:idx) = @n:num. Ixn n = x`;;

let abc_assembly_assemble_mask_code = new_definition
 `abc_assembly_assemble_mask_code (s:num) (g:num->num->int) =
    ixfun (abc_decoder_root s)
          (\rt. Ixc(Cx(real_of_int(abc_decoder_entry g rt))))`;;

let abc_assembly_assemble_mask_of = new_definition
 `abc_assembly_assemble_mask_of (s:num) (L:real) (m:idx) =
    @g. g IN abc_transport_box s L /\ abc_assembly_assemble_mask_code s g = m`;;

(* ------------------------------------------------------------------------- *)
(* Characteristic-zero data.                                                 *)
(* ------------------------------------------------------------------------- *)

let abc_assembly_assemble_data = new_definition
 `abc_assembly_assemble_data (seed:abc_seed) (r:abc_assembly_plan)
    (net:abc_assembly_network) (d:(A,num)abc_loose_probe_data) =
    abc_cost_data_mk d
      (IMAGE Ixn (abc_assembly_network_d net))
      (IMAGE (abc_assembly_assemble_mask_code (abc_seed_s seed))
             (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_start r)))
      (IMAGE (abc_assembly_assemble_mask_code (abc_seed_s seed))
             (abc_transport_box (abc_seed_s seed) (abc_assembly_plan_hub r)))
      (\x. abc_assembly_assemble_mask_code (abc_seed_s seed)
             (abc_assembly_network_minus net (abc_assembly_assemble_index x)))
      (\x. abc_assembly_assemble_mask_code (abc_seed_s seed)
             (abc_assembly_network_plus net (abc_assembly_assemble_index x)))
      (\i j x y. abc_assembly_network_r net i j
                   (abc_assembly_assemble_index x)
                   (abc_assembly_assemble_index y))`;;

let ABC_ASSEMBLY_ASSEMBLE_INDEX = prove
 (`!n. abc_assembly_assemble_index (Ixn n) = n`,
  REWRITE_TAC[abc_assembly_assemble_index; TR_BASIC_IDX_INJ; SELECT_REFL]);;

let ABC_ASSEMBLY_ASSEMBLE_MASK_CODE_INJ = prove
 (`!s (g:num->num->int) g'.
        g IN group_carrier(abc_decoder_g s integer_ring) /\
        g' IN group_carrier(abc_decoder_g s integer_ring) /\
        abc_assembly_assemble_mask_code s g =
        abc_assembly_assemble_mask_code s g'
        ==> g = g'`,
  ASM_SMT_TAC[abc_assembly_assemble_mask_code; TR_BASIC_IXFUN_EQ;
    FINITE_ABC_DECODER_ROOT; CX_INJ; ABC_DECODER_ENTRY_EXT]);;

let ABC_ASSEMBLY_ASSEMBLE_MASK_OF = prove
 (`!s L (g:num->num->int).
        g IN abc_transport_box s L
        ==> abc_assembly_assemble_mask_of s L
              (abc_assembly_assemble_mask_code s g) = g`,
  ASM_SMT_TAC[abc_assembly_assemble_mask_of; ABC_ASSEMBLY_ASSEMBLE_MASK_CODE_INJ;
    ABC_TRANSPORT_BOX_SUBSET]);;

let ABC_ASSEMBLY_ASSEMBLE_MASK_OF_IN = prove
 (`!s L m.
        m IN IMAGE (abc_assembly_assemble_mask_code s) (abc_transport_box s L)
        ==> abc_assembly_assemble_mask_of s L m IN abc_transport_box s L /\
            abc_assembly_assemble_mask_of s L m IN
              group_carrier(abc_decoder_g s integer_ring)`,
  REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[ABC_ASSEMBLY_ASSEMBLE_MASK_OF;
    ABC_TRANSPORT_BOX_SUBSET]);;

let ABC_ASSEMBLY_ASSEMBLE_EVEN_FIBERS = prove
 (`!s L (D:num->bool) (f:num->num->num->int).
        FINITE D /\ abc_transport_even_fibers D (abc_transport_box s L) f
        ==> abc_transport_even_fibers (IMAGE Ixn D)
              (IMAGE (abc_assembly_assemble_mask_code s)
                     (abc_transport_box s L))
              (\x. abc_assembly_assemble_mask_code s
                     (f (abc_assembly_assemble_index x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_even_fibers] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_IMAGE; ABC_ASSEMBLY_ASSEMBLE_INDEX; FUN_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:num->num->int` THEN DISCH_TAC THEN
  X_GEN_TAC `g':num->num->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h:num->num->int. h IN abc_transport_box s L
        ==> {x | x IN IMAGE Ixn D /\
                 abc_assembly_assemble_mask_code s
                   (f (abc_assembly_assemble_index x)) =
                 abc_assembly_assemble_mask_code s h} =
            IMAGE Ixn {j | j IN D /\ f j = h}`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[IN_IMAGE; ABC_ASSEMBLY_ASSEMBLE_INDEX;
      ABC_ASSEMBLY_ASSEMBLE_MASK_CODE_INJ; ABC_ASSEMBLY_ASSEMBLE_BOX_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:num->num->int. CARD(IMAGE Ixn {j | j IN D /\ f j = h}) =
                      CARD {j | j IN D /\ f j = h}`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARD_IMAGE_INJ; TR_BASIC_IDX_INJ; FINITE_RESTRICT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ABC_ASSEMBLY_ASSEMBLE_SPLIT_TRANSFER = prove
 (`!(r:A ring) (labs:L->bool) (Y:K->bool) (X:M->bool) (Y':P->bool)
    (X':Q->bool) n lam kappa B (Delta:L->num->K->M->A)
    (Delta':L->num->P->Q->A) (f:P->K) (g:Q->M).
        abc_cost_has_split r labs Y X n lam kappa B Delta /\
        (!y. y IN Y' ==> f y IN Y) /\ (!x. x IN X' ==> g x IN X) /\
        CARD X' = CARD X /\
        (!i j y x. i IN labs /\ j < n /\ y IN Y' /\ x IN X'
                   ==> Delta' i j y x = Delta i j (f y) (g x))
        ==> abc_cost_has_split r labs Y' X' n lam kappa B Delta'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_has_split] THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:L->K->M->A` (X_CHOOSE_THEN `E':L->K->M->A`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\i:L y:P x:Q. (E:L->K->M->A) i (f y) (g x)` THEN
  EXISTS_TAC `\i:L y:P x:Q. (E':L->K->M->A) i (f y) (g x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `(labs:L->bool) CROSS (Y:K->bool)`; `X:M->bool`;
      `(labs:L->bool) CROSS (Y':P->bool)`; `X':Q->bool`;
      `exp(--lam * B) * &(CARD(X:M->bool))`; `abc_cost_vcat (E:L->K->M->A)`;
      `\u:L#P. (FST u,(f:P->K)(SND u))`; `g:Q->M`]
      TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX) THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MATCH_MP_TAC EQ_IMP THEN ASM_SMT_TAC[TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ;
      RMATRIX_REINDEX_COMPONENT; ABC_COST_VCAT_APPLY];
    X_GEN_TAC `i:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `Y:K->bool`; `X:M->bool`; `Y':P->bool`; `X':Q->bool`;
      `exp(--kappa * B) * &(CARD(X:M->bool))`; `(E':L->K->M->A) i`;
      `f:P->K`; `g:Q->M`] TR_MATRIX_APPROX_LOW_RANK_SUBMATRIX) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_MATRIX_APPROX_BASIC_LOW_RANK_EQ THEN
    SIMP_TAC[RMATRIX_REINDEX_COMPONENT]]);;

let ABC_ASSEMBLY_ASSEMBLE_INDEX_BIJ = prove
 (`!D:num->bool. BIJ abc_assembly_assemble_index (IMAGE Ixn D) D`,
  REWRITE_TAC[BIJ; INJ; SURJ; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
              ABC_ASSEMBLY_ASSEMBLE_INDEX; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MESON_TAC[]);;

let ABC_ASSEMBLY_ASSEMBLE_LOG_CARD = prove
 (`!s L.
        1000 <= s /\ &s pow 4 <= L
        ==> log(&(CARD(IMAGE (abc_assembly_assemble_mask_code s)
                              (abc_transport_box s L)))) <=
            &4 * &s pow 3 * L`,
  ASM_SMT_TAC[CARD_IMAGE_INJ; ABC_TRANSPORT_BOX_FINITE;
    ABC_ASSEMBLY_ASSEMBLE_MASK_CODE_INJ; ABC_ASSEMBLY_ASSEMBLE_BOX_IN; CARD_EQ_0;
    ABC_TRANSPORT_BOX_ID; LIB_RLOG_POS; ABC_TRANSPORT_BOX_LOG_CARD]);;

let ABC_ASSEMBLY_ASSEMBLE_DATA = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network) (TT:num) (k:A ring)
    (d:(A,num)abc_loose_probe_data).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_assembly_network sc seed r q P net /\
        abc_assembly_fits sc TT q /\
        abc_probe_data k sc d /\
        (!i. i < abc_scale_big_n sc
             ==> abc_loose_probe_data_h d i = &TT * abc_seed_h seed i)
        ==> abc_cost_data k sc {i | i < abc_scale_big_n sc}
              (abc_assembly_assemble_data seed r net d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_assembly_network]) THEN
  ASM_SIMP_TAC[abc_assembly_assemble_data; abc_cost_data;
    abc_cost_data_to_loose_probe_data; abc_cost_data_d; abc_cost_data_minus_set;
    abc_cost_data_plus_set; abc_cost_data_minus; abc_cost_data_plus;
    abc_cost_data_r; FINITE_IMAGE; ABC_TRANSPORT_BOX_FINITE; IMAGE_EQ_EMPTY;
    ABC_ASSEMBLY_ASSEMBLE_EVEN_FIBERS; ETA_AX] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `abc_probe_data k sc (d:(A,num)abc_loose_probe_data)` THEN
    SIMP_TAC[abc_probe_data];
    MESON_TAC[ABC_TRANSPORT_BOX_ID];
    MESON_TAC[ABC_TRANSPORT_BOX_ID];
    ASM_SMT_TAC[ABC_ASSEMBLY_ASSEMBLE_LOG_CARD;
      ABC_ASSEMBLY_PLAN_BUDGET_START; abc_seed;
        ABC_ASSEMBLY_PLAN_THRESHOLD_PRIME];
    ASM_SMT_TAC[ABC_ASSEMBLY_ASSEMBLE_LOG_CARD;
      ABC_ASSEMBLY_PLAN_BUDGET_HUB; abc_seed; ABC_ASSEMBLY_PLAN_THRESHOLD_PRIME;
        ABC_ASSEMBLY_PLAN_START_LE_HUB];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`abc_assembly_network_d net`;
                   `IMAGE Ixn (abc_assembly_network_d net)`;
                   `abc_assembly_network_r net i j`;
                   `abc_assembly_assemble_index`;
                   `abc_assembly_assemble_index`]
      ABC_TRANSPORT_GOOD_DET_REINDEX) THEN
    ASM_SMT_TAC[ABC_ASSEMBLY_ASSEMBLE_INDEX_BIJ; ABC_ASSEMBLY_NETWORK_DET_NE;
      RING_DET_EQ; RMATRIX_REINDEX_COMPONENT];
    REWRITE_TAC[IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE; ABC_ASSEMBLY_ASSEMBLE_INDEX] THEN
    ASM_SMT_TAC[ABC_ASSEMBLY_NETWORK_SMALL; real_div; REAL_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Residue evidence at arbitrarily large primes.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ASSEMBLE_DECODABLE = prove
 (`!(sc:real#num) (seed:abc_seed) (r:abc_assembly_plan) (q:num)
    (P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int))
    (net:abc_assembly_network) (TT:num) (k:A ring)
    (d:(A,num)abc_loose_probe_data).
        abc_scale sc /\ abc_seed sc seed /\ abc_assembly_plan sc seed r /\
        abc_assembly_network sc seed r q P net /\
        abc_assembly_fits sc TT q /\
        abc_probe_data k sc d /\
        (!i. i < abc_scale_big_n sc
             ==> abc_loose_probe_data_h d i = &TT * abc_seed_h seed i) /\
        abc_decoder_packet_sys_strong (abc_seed_s seed) P (abc_scale_a sc) q /\
        (!p. prime p /\ ~(p = 2)
             ==> abc_decoder_packet_robust (:idx) (:num) (:idx) (:idx) (:idx)
                   (abc_seed_s seed) p (P p) (abc_scale_a sc) q) /\
        (!N. ?p. N <= p /\ prime p /\ ~(p = 2) /\
                 ?red:A->int.
                   ring_homomorphism(ring_of_integers k,integer_mod_ring p)
                     red /\
                   abc_seed_certified sc seed TT d p red)
        ==> abc_cost_data_decodable k sc
              (abc_assembly_assemble_data seed r net d)`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "cert") THEN
  ABBREV_TAC `s = abc_seed_s seed` THEN
  SUBGOAL_THEN `1000 <= s /\ ~(s = 0) /\ &s <= abc_scale_s sc`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_seed];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num` (X_CHOOSE_TAC `N1:num`) o
    MATCH_MP ABC_ASSEMBLY_PACKET_SIZE) THEN
  MP_TAC(ISPECL
   [`sc:real#num`; `s:num`; `TT:num`; `q:num`; `abc_seed_axis seed`;
    `abc_assembly_plan_a r`;
    `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
           ((num->num->int)->idx->idx->int)`;
    `IMAGE (abc_assembly_assemble_mask_code s)
       (abc_transport_box s (abc_assembly_plan_hub r))`;
    `abc_assembly_assemble_mask_of s (abc_assembly_plan_hub r)`]
    (INST_TYPE [`:num`,`:L`; `:idx`,`:Alt`; `:idx`,`:R`; `:idx`,`:C`]
       ABC_ASSEMBLY_MASKED_DECODE)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[abc_seed; abc_assembly_plan; ABC_ASSEMBLY_ASSEMBLE_MASK_OF_IN];
    DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "dec"))] THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_NETWORK_SPLIT) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ABC_TRANSPORT_EXPANSION_PACKET_SYS_OF_STRONG];
    DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "split"))] THEN
  REWRITE_TAC[abc_cost_data_decodable] THEN EXISTS_TAC `e:num` THEN
  X_GEN_TAC `N:num` THEN
  REMOVE_THEN "cert" (MP_TAC o SPEC `MAX N (MAX N1 (MAX N2 N3))`) THEN
  REWRITE_TAC[ARITH_RULE
   `MAX a (MAX b (MAX c d)) <= p <=> a <= p /\ b <= p /\ c <= p /\ d <= p`] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num` o
    GEN_REWRITE_RULE I [abc_decoder_packet_sys_strong]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(CONJUNCT1
    (REWRITE_RULE[abc_decoder_packet_strong; abc_decoder_packet] th))) THEN
  EXISTS_TAC
   `abc_cost_data_residue_mk (red:A->int)
      (abc_decoder_packet_v (P (p:num))) (abc_decoder_packet_b (P p))
      (abc_decoder_packet_pi (P p))
      (\m. abc_decoder_packet_f (P p)
             (abc_assembly_assemble_mask_of s (abc_assembly_plan_start r) m))
      (\i j m. abc_decoder_packet_f (P p)
             (group_mul (abc_decoder_g s integer_ring)
                (abc_assembly_assemble_mask_of s (abc_assembly_plan_hub r) m)
                (abc_decoder_central integer_ring s
                   (abc_assembly_plan_y seed r i j))))` THEN
  ASM_REWRITE_TAC[abc_cost_data_residue; abc_cost_data_residue_red;
    abc_cost_data_residue_v; abc_cost_data_residue_b; abc_cost_data_residue_pi;
    abc_cost_data_residue_fminus; abc_cost_data_residue_fplus;
    abc_assembly_assemble_data; abc_cost_data_to_loose_probe_data;
    abc_cost_data_d; abc_cost_data_minus_set; abc_cost_data_plus_set;
    abc_cost_data_minus; abc_cost_data_plus; abc_cost_data_r] THEN
  SUBGOAL_THEN
   `!i j. abc_decoder_central integer_ring s (abc_assembly_plan_y seed r i j)
          IN group_carrier(abc_decoder_g s integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_CENTRAL_IN; INTEGER_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; ABC_ASSEMBLY_ASSEMBLE_MASK_OF_IN] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_ASSEMBLY_PACKET_ASPECT];
    REMOVE_THEN "split" (MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT]
      ABC_ASSEMBLY_ASSEMBLE_SPLIT_TRANSFER) THEN
    MAP_EVERY EXISTS_TAC
     [`\u:idx#idx. (abc_assembly_assemble_index (FST u),SND u)`;
      `\u:idx#idx. (abc_assembly_assemble_index (FST u),SND u)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ABC_ASSEMBLY_ASSEMBLE_INDEX];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ABC_ASSEMBLY_ASSEMBLE_INDEX];
      SUBGOAL_THEN `FINITE (abc_assembly_network_d net)` ASSUME_TAC THENL
       [UNDISCH_TAC `abc_assembly_network sc seed r q P net` THEN
        SIMP_TAC[abc_assembly_network];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_CROSS; FINITE_IMAGE; CARD_IMAGE_INJ; TR_BASIC_IDX_INJ];
      MP_TAC(REWRITE_RULE[abc_assembly_network; abc_transport_even_fibers]
        (ASSUME `abc_assembly_network sc seed r q P net`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ABC_ASSEMBLY_ASSEMBLE_INDEX; ABC_TRANSPORT_DISCREPANCY_APPLY;
        ABC_TRANSPORT_RED_APPLY; ABC_ASSEMBLY_ASSEMBLE_MASK_OF]];
    REMOVE_THEN "dec" (MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[abc_assembly_plan_y] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `abc_probe_data k sc (d:(A,num)abc_loose_probe_data)` THEN
      SIMP_TAC[abc_probe_data; abc_loose_probe_data];
      UNDISCH_TAC `abc_seed_certified sc seed TT
                     (d:(A,num)abc_loose_probe_data) p (red:A->int)` THEN
      ASM_REWRITE_TAC[abc_seed_certified; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* Proof of Assembly.                                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_ASSEMBLY_ASSEMBLY = prove
 (`!(sc:real#num) (seed:abc_seed) (k:A ring).
      abc_scale sc /\ abc_seed sc seed /\ field k /\ number_field k /\
      abc_seed_gives_probes sc seed k
      ==> !h0:real.
            ?d:(A,num)abc_cost_data.
              abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
              (!i. i < abc_scale_big_n sc
                   ==> abc_loose_probe_data_wins k sc
                         (abc_cost_data_to_loose_probe_data d) i) /\
              abc_cost_data_tall {i | i < abc_scale_big_n sc} d h0 /\
              abc_cost_data_decodable k sc d`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `h0:real` THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_PLAN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:abc_assembly_plan`) THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_NETWORKS_EXIST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num`
    (X_CHOOSE_THEN `Nn:num` (LABEL_TAC "net"))) THEN
  MP_TAC(SPECL [`sc:real#num`;
                `\q. abc_seed_s seed EXP 3 <= q /\ Nn <= q`]
    ABC_ASSEMBLY_EVENTUALLY_FIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Nf:num` (LABEL_TAC "fit"))] THEN
  X_CHOOSE_THEN `u:num` (LABEL_TAC "probes")
   (REWRITE_RULE[abc_seed_gives_probes]
     (ASSUME `abc_seed_gives_probes sc seed (k:A ring)`)) THEN
  X_CHOOSE_THEN `Nt:num` (LABEL_TAC "tall")
   (ISPECL [`h0:real`; `u:num`; `2 * v`] ABC_ASSEMBLY_ASSEMBLE_TALL) THEN
  REMOVE_THEN "probes" (MP_TAC o SPEC `MAX Nf Nt`) THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= x <=> a <= x /\ b <= x`] THEN
  DISCH_THEN(X_CHOOSE_THEN `TT:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `d:(A,num)abc_loose_probe_data` STRIP_ASSUME_TAC))) THEN
  REMOVE_THEN "fit" (MP_TAC o SPEC `TT:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(:idx)`; `(:num)`; `(:idx)`; `(:idx)`; `(:idx)`;
                 `abc_seed_s seed`] ABC_DECODER_DECODER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ABC_SEED_TWO_LE_S]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `abc_scale_a sc`) THEN
  ASM_SIMP_TAC[ABC_SCALE_A_POS; ABC_SCALE_A_LE] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `P:num->(idx->bool)#(idx->bool)#(idx->idx->int)#
            ((num->num->int)->idx->idx->int)` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "net" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(X_CHOOSE_THEN `net:abc_assembly_network`
    STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  EXISTS_TAC `abc_assembly_assemble_data seed r net
                (d:(A,num)abc_loose_probe_data)` THEN
  MP_TAC(SPEC_ALL ABC_ASSEMBLY_ASSEMBLE_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[abc_assembly_assemble_data; abc_cost_data_to_loose_probe_data;
     ABC_PROBE_DATA_WINS];
    REMOVE_THEN "tall" (MP_TAC o SPEC `TT:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[abc_assembly_assemble_data;
      abc_cost_data_to_loose_probe_data; abc_cost_data_d] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[abc_assembly_network; CARD_IMAGE_INJ; LE_TRANS; EXP_EXP;
       EXP_MONO_LE_IMP; abc_assembly_fits];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; ABC_SEED_ONE_LE_H]];
    MP_TAC(SPEC_ALL ABC_ASSEMBLY_ASSEMBLE_DECODABLE) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The finite obstruction.                                                   *)
(* ------------------------------------------------------------------------- *)

let ABC_FINITE_OBSTRUCTION = prove
 (`!sc seed (Kc:complex->bool).
       abc_scale sc /\ abc_seed sc seed /\
       number_field (subfield_generated complex_ring Kc)
      ==> ~abc_seed_gives_probes sc seed (subfield_generated complex_ring Kc)`,
  ASM_SMT_TAC[ABC_COST_NO_TRANSPORT; ABC_ASSEMBLY_ASSEMBLY;
    FIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING]);;
