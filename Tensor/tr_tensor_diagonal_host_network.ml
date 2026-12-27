(* ------------------------------------------------------------------------- *)
(* Distributed verification of traces of networks on the hypercube host:     *)
(* blocks of records at each processor (layout: site, slot, flatten),        *)
(* networks (layers of updates that peek at the partner position across one  *)
(* bit), their traces, the local check of a trace at a processor from its    *)
(* neighbourhood, the bit cost of that check; Batcher sorting and the cyclic *)
(* shift as networks.                                                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_dsl.ml,                *)
(* Tensor/tr_tensor_diagonal_dsl_logic.ml and Tensor/tr_shared_batcher.ml):  *)
(* - A position on b bits is a number below 2 EXP b; a block of 2 EXP h      *)
(*   records is a function num->A (only the values below 2 EXP h matter);    *)
(*   tr_tensor_diagonal_host_block_codec h c is the array codec over the     *)
(*   numbers below 2 EXP h, whose domain is a cartesian_product (EXTENSIONAL *)
(*   blocks). Equations between blocks are stated pointwise below 2 EXP h    *)
(*   (as in Tensor/tr_shared_batcher.ml).                                    *)
(* - The partner of i across the bit j is tr_batcher_partner j i; bit j of   *)
(*   n is ODD(n DIV 2 EXP j).                                                *)
(* - tr_tensor_diagonal_host_site s p is the number whose bits below L are   *)
(*   p; its inverse is tr_tensor_diagonal_host_unsite s (values in           *)
(*   tr_tensor_diagonal_scale_pid s). tr_tensor_diagonal_host_slot s h (p,i) *)
(*   is the site of p times 2 EXP h plus i; its bijectivity is               *)
(*   TR_TENSOR_DIAGONAL_HOST_SLOT. tr_tensor_diagonal_host_flatten s h x     *)
(*   reads x at the unsite of j DIV 2 EXP h and at j MOD 2 EXP h.            *)
(* - The directions are the set tr_tensor_diagonal_host_dir s of num option  *)
(*   values (NONE, and SOME j for j below L); tr_tensor_diagonal_host_look   *)
(*   s p d is p for NONE and the neighbour of p across j for SOME j;         *)
(*   tr_tensor_diagonal_host_star s x p is                                   *)
(*   \d. x (tr_tensor_diagonal_host_look s p d);                             *)
(*   tr_tensor_diagonal_host_partner_index has an unused scale argument.     *)
(* - A network on b bits over the record type A is a tuple (depth, dir,      *)
(*   upd, run) of the type (A)tr_tensor_diagonal_host_net, with the          *)
(*   projections tr_tensor_diagonal_host_net_depth, _net_dir, _net_upd and   *)
(*   _net_run; its validity is tr_tensor_diagonal_host_net b N (dir t below  *)
(*   b for t below depth; run x 0 agrees with x and run x (t + 1) follows    *)
(*   the update rule, at all positions below 2 EXP b). The layers of a       *)
(*   trace are the numbers t with t <= depth. A trace is a function          *)
(*   num->num->A; the correct trace tr_tensor_diagonal_host_net_trace is     *)
(*   RESTRICTION-ed to t <= depth and positions below 2 EXP h, so that it    *)
(*   lies in the trace codec domain when its entries do.                     *)
(* - The arguments are typed by explicit hypotheses:                         *)
(*   tr_tensor_diagonal_host_net_check, tr_tensor_diagonal_host_net_quick    *)
(*   and the test lemmas quantify over t < depth and i < 2 EXP h.            *)
(*   tr_tensor_diagonal_host_net_trace, _net_check and _net_quick take the   *)
(*   scale and h explicitly, tr_tensor_diagonal_host_net_test_cost and       *)
(*   _net_trace_codec take h.                                                *)
(* - TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF and                               *)
(*   TR_TENSOR_DIAGONAL_HOST_CHECK_SORTED_IFF state the equality of trace    *)
(*   families pointwise (p IN tr_tensor_diagonal_scale_pid s, t <= depth,    *)
(*   i < 2 EXP h), since the equality of the functions would be false        *)
(*   outside the typed arguments.                                            *)
(* - tr_tensor_diagonal_host_net_quick quantifies over update arguments f,   *)
(*   g with values in the codec domain on the carrier.                       *)
(*   TR_TENSOR_DIAGONAL_HOST_NET_TEST (used in                               *)
(*   Tensor/tr_tensor_diagonal_host_cargo.ml) and                            *)
(*   TR_TENSOR_DIAGONAL_HOST_TEST_SORTED assume the validity of the codec,   *)
(*   the typing of the blocks and traces (members of the codec domains on    *)
(*   the carrier, for the directions of tr_tensor_diagonal_host_dir s), and  *)
(*   TR_TENSOR_DIAGONAL_HOST_NET_TEST also that the update keeps values in   *)
(*   the codec domain; for the sorter and the shift this closure is          *)
(*   TR_TENSOR_DIAGONAL_HOST_SORTER_UPD / TR_TENSOR_DIAGONAL_HOST_SHIFT_UPD. *)
(* - The linear order is an explicit relation le:A->A->bool (as in           *)
(*   Tensor/tr_shared_batcher.ml); the minimum of x and y is if le x y then  *)
(*   x else y, the maximum is if le x y then y else x. Theorems that need    *)
(*   the order axioms (output equals the sorted block) assume totality,      *)
(*   transitivity and antisymmetry; TR_TENSOR_DIAGONAL_HOST_SORTER_QUICK and *)
(*   TR_TENSOR_DIAGONAL_HOST_TEST_SORTED need none. Monotone is written out  *)
(*   below 2 EXP b.                                                          *)
(* - TR_TENSOR_DIAGONAL_HOST_SORTER_SUM is stated for integer sums (its use  *)
(*   in Tensor/tr_tensor_diagonal_host_cargo.ml).                            *)
(* - The validity of the sorter and of the shift as networks is              *)
(*   TR_TENSOR_DIAGONAL_HOST_SORTER_NET and                                  *)
(*   TR_TENSOR_DIAGONAL_HOST_SHIFT_NET. tr_tensor_diagonal_host_prev takes   *)
(*   the modulus n explicitly.                                               *)
(* - The devices of the shift are the constants                              *)
(*   tr_tensor_diagonal_host_shift_owe and                                   *)
(*   tr_tensor_diagonal_host_shift_source (the latter takes the bit width    *)
(*   b).                                                                     *)
(* - No validity of the scale is needed in this file.                        *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 96 of the 101 theorems of this file are kept. *)

type_invention_error := false;;
needs "Tensor/tr_shared_batcher.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_logic.ml";;
needs "Tensor/tr_tensor_diagonal_host.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Layout: positions, blocks, sites and slots.                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_block_codec = new_definition
 `tr_tensor_diagonal_host_block_codec h (c:diagonal_codec) =
    tr_tensor_diagonal_codec_pi {i:num | i < 2 EXP h} (\i:num. c)`;;

(* Validity, domain and length of the block codec.                           *)

let TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC = prove
 (`!h (c:diagonal_codec).
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_host_block_codec h c) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_block_codec h c) =
         cartesian_product {i:num | i < 2 EXP h} (\i. tr_tensor_diagonal_codec_dom c) /\
         tr_tensor_diagonal_codec_len (tr_tensor_diagonal_host_block_codec h c) =
         2 EXP h * tr_tensor_diagonal_codec_len c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_block_codec] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_PI THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    REWRITE_TAC[tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_LEN_PI; FINITE_NUMSEG_LT; tr_tensor_diagonal_codec;
      NSUM_CONST; CARD_NUMSEG_LT]]);;

let TR_TENSOR_DIAGONAL_HNET_BIT_LT = prove
 (`!a k t. a < 2 EXP k /\ k <= t ==> ~ODD(a DIV 2 EXP t)`,
  ASM_SMT_TAC[DIV_LT; LTE_TRANS; LE_EXP]);;

let TR_TENSOR_DIAGONAL_HOST_POS_EXT = prove
 (`!b i i'. i < 2 EXP b /\ i' < 2 EXP b /\
            (!j. j < b ==> (ODD(i DIV 2 EXP j) <=> ODD(i' DIV 2 EXP j)))
            ==> i = i'`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSL_NAT_BITS_EQ; tr_tensor_diagonal_nat_testbit;
    TR_TENSOR_DIAGONAL_HNET_BIT_LT]);;

let tr_tensor_diagonal_host_site = new_definition
 `tr_tensor_diagonal_host_site s (p:num->bool) =
    nsum {j:num | j < tr_tensor_diagonal_scale_L s} (\j. if p j then 2 EXP j else 0)`;;

(* The inverse of site.                                                      *)

let tr_tensor_diagonal_host_unsite = new_definition
 `tr_tensor_diagonal_host_unsite s n =
    RESTRICTION {j:num | j < tr_tensor_diagonal_scale_L s} (\j. ODD(n DIV 2 EXP j))`;;

let TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT = prove
 (`!a b k t. a < 2 EXP k
             ==> (ODD((a + b * 2 EXP k) DIV 2 EXP t) <=>
                  if t < k then ODD(a DIV 2 EXP t) else ODD(b DIV 2 EXP (t - k)))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `a + b * 2 EXP k = (b * 2 EXP (k - t)) * 2 EXP t + a` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MULT_ASSOC; GSYM EXP_ADD] THEN
      SUBGOAL_THEN `k - t + t = k` SUBST1_TAC THENL [ASM_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; EXP_2_NE_0; ODD_ADD; ODD_MULT; ODD_EXP; ARITH;
      ARITH_RULE `t < k ==> ~(k - t = 0)`];
    ASM_SMT_TAC[EXP_ADD; DIV_DIV; DIV_UNIQ]]);;

let TR_TENSOR_DIAGONAL_HNET_BIN = prove
 (`!n (q:num->bool).
     nsum {j | j < n} (\j. if q j then 2 EXP j else 0) < 2 EXP n /\
     !t. ODD(nsum {j | j < n} (\j. if q j then 2 EXP j else 0) DIV 2 EXP t) <=> t < n /\ q t`,
  INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG_LT] THENL
   [SIMP_TAC[LT; DIV_LT; EXP_LT_0; ARITH_EQ; ODD]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num->bool`) THEN
  ABBREV_TAC `a = nsum {j | j < n} (\j. if (q:num->bool) j then 2 EXP j else 0)` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(q:num->bool) n` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THENL
   [CONJ_TAC THENL [REWRITE_TAC[EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN
    MP_TAC(SPECL [`a:num`; `1`; `n:num`; `t:num`] TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `t < n ==> t < SUC n`]; ALL_TAC] THEN
    ASM_CASES_TAC `t:num = n` THENL
     [ASM_REWRITE_TAC[SUB_REFL; DIV_1; ARITH; ARITH_RULE `n < SUC n`]; ALL_TAC] THEN
    SUBGOAL_THEN `1 DIV 2 EXP (t - n) = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_LT THEN MP_TAC(SPECL [`2`; `0`; `t - n:num`] LT_EXP) THEN
      REWRITE_TAC[EXP] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC];
    ASM_SMT_TAC[EXP]]);;

(* site is a bijection from the pids onto the numbers below 2 EXP L.         *)

let TR_TENSOR_DIAGONAL_HOST_SITE = prove
 (`!s. (!p. tr_tensor_diagonal_host_site s p < 2 EXP tr_tensor_diagonal_scale_L s) /\
       (!n. tr_tensor_diagonal_host_unsite s n IN tr_tensor_diagonal_scale_pid s) /\
       (!p. p IN tr_tensor_diagonal_scale_pid s
            ==> tr_tensor_diagonal_host_unsite s (tr_tensor_diagonal_host_site s p) = p) /\
       (!n. n < 2 EXP tr_tensor_diagonal_scale_L s
            ==> tr_tensor_diagonal_host_site s (tr_tensor_diagonal_host_unsite s n) = n)`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_site; TR_TENSOR_DIAGONAL_HNET_BIN];
    ASM_SIMP_TAC[tr_tensor_diagonal_scale_pid; tr_tensor_diagonal_host_unsite; IN_ELIM_THM;
      TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; RESTRICTION];
    X_GEN_TAC `p:num->bool` THEN
    REWRITE_TAC[tr_tensor_diagonal_scale_pid; IN_ELIM_THM; TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_host_unsite; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_host_site; TR_TENSOR_DIAGONAL_HNET_BIN];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_POS_EXT THEN
    EXISTS_TAC `tr_tensor_diagonal_scale_L s` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_host_site; TR_TENSOR_DIAGONAL_HNET_BIN;
      tr_tensor_diagonal_host_unsite; RESTRICTION]]);;

let TR_TENSOR_DIAGONAL_HOST_SITE_TEST_BIT = prove
 (`!s p j. j < tr_tensor_diagonal_scale_L s
           ==> (ODD(tr_tensor_diagonal_host_site s p DIV 2 EXP j) <=> p j)`,
  SIMP_TAC[tr_tensor_diagonal_host_site; TR_TENSOR_DIAGONAL_HNET_BIN]);;

let TR_TENSOR_DIAGONAL_HNET_BIT3 = prove
 (`!r c m j t. r < 2 EXP j /\ c < 2
               ==> (ODD((r + (c + m * 2) * 2 EXP j) DIV 2 EXP t) <=>
                    if t < j then ODD(r DIV 2 EXP t)
                    else if t = j then ODD c else ODD(m DIV 2 EXP (t - (j + 1))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:num`; `m:num`; `1`; `t - j:num`] TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `t:num = j` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[SUB_REFL; ARITH; DIV_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t - j < 1) /\ t - j - 1 = t - (j + 1)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let TR_TENSOR_DIAGONAL_HNET_DECOMP = prove
 (`!i j. i = i MOD 2 EXP j + ((i DIV 2 EXP j) MOD 2 + (i DIV 2 EXP j DIV 2) * 2) * 2 EXP j /\
         i MOD 2 EXP j < 2 EXP j /\ (i DIV 2 EXP j) MOD 2 < 2`,
  ASM_SMT_TAC[EXP_2_NE_0]);;

let TR_TENSOR_DIAGONAL_HNET_PARTNER_DECOMP = prove
 (`!r c m j. r < 2 EXP j /\ c < 2
             ==> tr_batcher_partner j (r + (c + m * 2) * 2 EXP j) = r + ((1 - c) + m * 2) * 2 EXP j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(r + (c + m * 2) * 2 EXP j) DIV 2 EXP j = c + m * 2` ASSUME_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_batcher_partner] THEN
  SUBGOAL_THEN `c = 0 \/ c = 1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH_RULE `(ODD 0 <=> F) /\ (ODD 1 <=> T) /\ (ODD 2 <=> F)`] THEN
  ARITH_TAC);;

let TR_TENSOR_DIAGONAL_HOST_XOR_BIT_BIT = prove
 (`!j i t. ODD(tr_batcher_partner j i DIV 2 EXP t) <=> ~(ODD(i DIV 2 EXP t) <=> j = t)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HNET_DECOMP) THEN
  SPEC_TAC(`i DIV 2 EXP j DIV 2`,`m:num`) THEN
  SPEC_TAC(`(i DIV 2 EXP j) MOD 2`,`c:num`) THEN
  SPEC_TAC(`i MOD 2 EXP j`,`r:num`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HNET_PARTNER_DECOMP] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BIT3; ARITH]);;

let TR_TENSOR_DIAGONAL_HOST_SITE_NEIGHBOR = prove
 (`!s p j. j < tr_tensor_diagonal_scale_L s
           ==> tr_tensor_diagonal_host_site s (tr_tensor_diagonal_scale_neighbor s p j) =
               tr_batcher_partner j (tr_tensor_diagonal_host_site s p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_POS_EXT THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE; TR_BATCHER_PARTNER_LT;
    TR_TENSOR_DIAGONAL_HOST_SITE_TEST_BIT; TR_TENSOR_DIAGONAL_HOST_XOR_BIT_BIT;
    tr_tensor_diagonal_scale_neighbor]);;

let tr_tensor_diagonal_host_slot = new_definition
 `tr_tensor_diagonal_host_slot s h (z:(num->bool)#num) =
    tr_tensor_diagonal_host_site s (FST z) * 2 EXP h + SND z`;;

let TR_TENSOR_DIAGONAL_HNET_SLOT_BOUND = prove
 (`!a b x y. a < 2 EXP x /\ b < 2 EXP y ==> a * 2 EXP y + b < 2 EXP (x + y)`,
  REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `(a + 1) * 2 EXP y` THEN ASM_SMT_TAC[EXP_ADD;
    LE_MULT_RCANCEL]);;

(* slot is a bijection from the pairs of a pid and a number below 2 EXP h    *)
(* onto the numbers below 2 EXP (L + h).                                     *)

let TR_TENSOR_DIAGONAL_HOST_SLOT = prove
 (`!s h. BIJ (tr_tensor_diagonal_host_slot s h)
             (tr_tensor_diagonal_scale_pid s CROSS {i:num | i < 2 EXP h})
             {j:num | j < 2 EXP (tr_tensor_diagonal_scale_L s + h)}`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[BIJ; INJ; SURJ; FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
    tr_tensor_diagonal_host_slot; TR_TENSOR_DIAGONAL_HNET_SLOT_BOUND;
    TR_TENSOR_DIAGONAL_HOST_SITE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[DIV_MULT_ADD; DIV_LT; TR_TENSOR_DIAGONAL_HOST_SITE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SITE; RDIV_LT_EQ; EXP_ADD]]);;

let TR_TENSOR_DIAGONAL_HOST_SLOT_LT = prove
 (`!s h p i. i < 2 EXP h
             ==> tr_tensor_diagonal_host_slot s h (p,i) < 2 EXP (tr_tensor_diagonal_scale_L s + h)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_slot; TR_TENSOR_DIAGONAL_HNET_SLOT_BOUND;
    TR_TENSOR_DIAGONAL_HOST_SITE]);;

let tr_tensor_diagonal_host_flatten = new_definition
 `tr_tensor_diagonal_host_flatten s h (x:(num->bool)->num->A) =
    \j. x (tr_tensor_diagonal_host_unsite s (j DIV 2 EXP h)) (j MOD 2 EXP h)`;;

let TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT = prove
 (`!s h (x:(num->bool)->num->A) p i.
     p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP h
     ==> tr_tensor_diagonal_host_flatten s h x (tr_tensor_diagonal_host_slot s h (p,i)) = x p i`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_flatten; tr_tensor_diagonal_host_slot; DIV_MULT_ADD;
    MOD_MULT_ADD; EXP_2_NE_0; DIV_LT; MOD_LT; ADD_CLAUSES; TR_TENSOR_DIAGONAL_HOST_SITE]);;

let TR_TENSOR_DIAGONAL_HOST_BIT_SLOT = prove
 (`!s h w (U:X->bool) S k (p:X->num->bool) i j.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p /\ i < 2 EXP h
     ==> tr_tensor_diagonal_bit w U S k
           (\x. ODD(tr_tensor_diagonal_host_slot s h (p x,i) DIV 2 EXP j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_slot] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT] THEN
  ASM_CASES_TAC `j < h` THEN ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN
  ASM_CASES_TAC `j - h < tr_tensor_diagonal_scale_L s` THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_SITE_TEST_BIT] THEN
    UNDISCH_TAC `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w (U:X->bool) S k
                   (p:X->num->bool)` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_scale_pid_codec; tr_tensor_diagonal_codec_easy;
      tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN EXISTS_TAC `\x:X. F` THEN
    REWRITE_TAC[TR_TENSOR_DIAGONAL_BIT_CONST] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_LT;
      TR_TENSOR_DIAGONAL_HOST_SITE]]);;

(* ------------------------------------------------------------------------- *)
(* Directions and neighbourhoods.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_dir = new_definition
 `tr_tensor_diagonal_host_dir s =
    (NONE:num option) INSERT IMAGE SOME {j:num | j < tr_tensor_diagonal_scale_L s}`;;

let tr_tensor_diagonal_host_look = new_definition
 `tr_tensor_diagonal_host_look s (p:num->bool) (d:num option) =
    tr_tensor_diagonal_option_elim p (tr_tensor_diagonal_scale_neighbor s p) d`;;

let TR_TENSOR_DIAGONAL_HOST_LOOK_NONE = prove
 (`!s p. tr_tensor_diagonal_host_look s p NONE = p`,
  REWRITE_TAC[tr_tensor_diagonal_host_look; tr_tensor_diagonal_option_elim]);;

(* Looking in a direction stays among the pids.                              *)

let TR_TENSOR_DIAGONAL_HOST_LOOK_PID = prove
 (`!s p d. p IN tr_tensor_diagonal_scale_pid s /\ d IN tr_tensor_diagonal_host_dir s
           ==> tr_tensor_diagonal_host_look s p d IN tr_tensor_diagonal_scale_pid s`,
  REWRITE_TAC[tr_tensor_diagonal_host_dir; IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_tensor_diagonal_host_look; tr_tensor_diagonal_option_elim] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID THEN ASM_REWRITE_TAC[]);;

let tr_tensor_diagonal_host_star = new_definition
 `tr_tensor_diagonal_host_star s (x:(num->bool)->A) p =
    \d. x (tr_tensor_diagonal_host_look s p d)`;;

let tr_tensor_diagonal_host_partner_index = new_definition
 `tr_tensor_diagonal_host_partner_index (s:tr_tensor_diagonal_scale) h j i =
    if j < h then ((NONE:num option),tr_batcher_partner j i) else (SOME (j - h),i)`;;

let TR_TENSOR_DIAGONAL_HOST_XOR_BIT_SLOT = prove
 (`!s h p i j.
     i < 2 EXP h /\ j < tr_tensor_diagonal_scale_L s + h
     ==> tr_batcher_partner j (tr_tensor_diagonal_host_slot s h (p,i)) =
         tr_tensor_diagonal_host_slot s h
           (tr_tensor_diagonal_host_look s p (FST (tr_tensor_diagonal_host_partner_index s h j i)),
            SND (tr_tensor_diagonal_host_partner_index s h j i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_partner_index; tr_tensor_diagonal_host_slot] THEN
  COND_CASES_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_look; tr_tensor_diagonal_option_elim] THENL
   [ASM_SIMP_TAC[TR_BATCHER_PARTNER_LOCAL]; ALL_TAC] THEN
  SUBGOAL_THEN `h <= j /\ j - h < tr_tensor_diagonal_scale_L s` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BATCHER_PARTNER_CROSS; TR_TENSOR_DIAGONAL_HOST_SITE_NEIGHBOR]);;

(* ------------------------------------------------------------------------- *)
(* Finite conjunctions and arrays over the numbers below n.                  *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN = prove
 (`!w (U:X->bool) S k n (R:num->X->bool).
     (!i. i < n ==> tr_tensor_diagonal_bit w U S k (R i))
     ==> tr_tensor_diagonal_bit w U S (n * (k + 1)) (\x. !i. i < n ==> R i x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `U:X->bool`; `S:(X->bool)->bool`; `k:num`; `R:num->X->bool`; `{i:num | i < n}`]
           TR_TENSOR_DIAGONAL_TEST_ALL) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN = prove
 (`!(c:diagonal_codec) w k n.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_codec_pi {i:num | i < n} (\i. c)) w
           (n * (k + 1))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_FAST_PI; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Networks.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_net_INDUCT,tr_tensor_diagonal_host_net_RECURSION = define_type
 "tr_tensor_diagonal_host_net =
    tr_tensor_diagonal_host_mk_net num (num->num) (num->num->A->A->A) ((num->A)->num->num->A)";;

let tr_tensor_diagonal_host_net_depth = define
 `tr_tensor_diagonal_host_net_depth
    (tr_tensor_diagonal_host_mk_net n dr (up:num->num->A->A->A) rn) = n`;;

let tr_tensor_diagonal_host_net_dir = define
 `tr_tensor_diagonal_host_net_dir
    (tr_tensor_diagonal_host_mk_net n dr (up:num->num->A->A->A) rn) = dr`;;

let tr_tensor_diagonal_host_net_upd = define
 `tr_tensor_diagonal_host_net_upd
    (tr_tensor_diagonal_host_mk_net n dr (up:num->num->A->A->A) rn) = up`;;

let tr_tensor_diagonal_host_net_run = define
 `tr_tensor_diagonal_host_net_run
    (tr_tensor_diagonal_host_mk_net n dr (up:num->num->A->A->A) rn) = rn`;;

let tr_tensor_diagonal_host_net = new_definition
 `tr_tensor_diagonal_host_net b (N:(A)tr_tensor_diagonal_host_net) <=>
    (!t. t < tr_tensor_diagonal_host_net_depth N ==> tr_tensor_diagonal_host_net_dir N t < b) /\
    (!x i. i < 2 EXP b ==> tr_tensor_diagonal_host_net_run N x 0 i = x i) /\
    (!x t i. t < tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP b
             ==> tr_tensor_diagonal_host_net_run N x (t + 1) i =
                 tr_tensor_diagonal_host_net_upd N t i (tr_tensor_diagonal_host_net_run N x t i)
                   (tr_tensor_diagonal_host_net_run N x t
                      (tr_batcher_partner (tr_tensor_diagonal_host_net_dir N t) i)))`;;

let tr_tensor_diagonal_host_net_output = new_definition
 `tr_tensor_diagonal_host_net_output (N:(A)tr_tensor_diagonal_host_net) x =
    tr_tensor_diagonal_host_net_run N x (tr_tensor_diagonal_host_net_depth N)`;;

let tr_tensor_diagonal_host_net_trace_codec = new_definition
 `tr_tensor_diagonal_host_net_trace_codec h (N:(A)tr_tensor_diagonal_host_net)
                (c:diagonal_codec) =
    tr_tensor_diagonal_codec_pi {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
      (\t:num. tr_tensor_diagonal_host_block_codec h c)`;;

(* Validity and domain of the trace codec.                                   *)

let TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC = prove
 (`!h (N:(A)tr_tensor_diagonal_host_net) (c:diagonal_codec).
     tr_tensor_diagonal_codec c
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_host_net_trace_codec h N c) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_net_trace_codec h N c) =
         cartesian_product {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
           (\t. cartesian_product {i:num | i < 2 EXP h} (\i. tr_tensor_diagonal_codec_dom c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_net_trace_codec] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_PI; FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
    tr_tensor_diagonal_codec_pi; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let tr_tensor_diagonal_host_net_trace = new_definition
 `tr_tensor_diagonal_host_net_trace s h (N:(A)tr_tensor_diagonal_host_net)
                (x:(num->bool)->num->A) p =
    RESTRICTION {t:num | t < tr_tensor_diagonal_host_net_depth N + 1}
      (\t. RESTRICTION {i:num | i < 2 EXP h}
             (\i. tr_tensor_diagonal_host_net_run N (tr_tensor_diagonal_host_flatten s h x) t
                    (tr_tensor_diagonal_host_slot s h (p,i))))`;;

let tr_tensor_diagonal_host_net_check = new_definition
 `tr_tensor_diagonal_host_net_check s h (N:(A)tr_tensor_diagonal_host_net) p (x:num->A)
                (v:num option->num->num->A) <=>
    (!i. i < 2 EXP h ==> v NONE 0 i = x i) /\
    (!t i. t < tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h
           ==> v NONE (t + 1) i =
               tr_tensor_diagonal_host_net_upd N t (tr_tensor_diagonal_host_slot s h (p,i))
                 (v NONE t i)
                 (v (FST (tr_tensor_diagonal_host_partner_index s h (tr_tensor_diagonal_host_net_dir N t) i)) t
                    (SND (tr_tensor_diagonal_host_partner_index s h (tr_tensor_diagonal_host_net_dir N t) i))))`;;

let TR_TENSOR_DIAGONAL_HNET_PI = prove
 (`!s h j i p.
     i < 2 EXP h /\ j < tr_tensor_diagonal_scale_L s + h
     ==> SND (tr_tensor_diagonal_host_partner_index s h j i) < 2 EXP h /\
         FST (tr_tensor_diagonal_host_partner_index s h j i) IN tr_tensor_diagonal_host_dir s /\
         (p IN tr_tensor_diagonal_scale_pid s
          ==> tr_tensor_diagonal_host_look s p (FST (tr_tensor_diagonal_host_partner_index s h j i)) IN
              tr_tensor_diagonal_scale_pid s)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_partner_index; tr_tensor_diagonal_host_dir; IN_IMAGE;
    TR_TENSOR_DIAGONAL_HOST_LOOK_PID;
    TR_BATCHER_PARTNER_LT]);;

let TR_TENSOR_DIAGONAL_HNET_TRACE_APPLY = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) x p t i.
     t <= tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h
     ==> tr_tensor_diagonal_host_net_trace s h N x p t i =
         tr_tensor_diagonal_host_net_run N (tr_tensor_diagonal_host_flatten s h x) t
           (tr_tensor_diagonal_host_slot s h (p,i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_host_net_trace; RESTRICTION; IN_ELIM_THM;
    ARITH_RULE `t <= d ==> t < d + 1`]);;

let TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CHECK = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) x p.
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N /\
     p IN tr_tensor_diagonal_scale_pid s
     ==> tr_tensor_diagonal_host_net_check s h N p (x p)
           (tr_tensor_diagonal_host_star s (tr_tensor_diagonal_host_net_trace s h N x) p)`,
  REWRITE_TAC[tr_tensor_diagonal_host_net] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_check; tr_tensor_diagonal_host_star;
              TR_TENSOR_DIAGONAL_HOST_LOOK_NONE] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_TRACE_APPLY; TR_TENSOR_DIAGONAL_HOST_SLOT_LT;
    TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT;
    TR_TENSOR_DIAGONAL_HNET_PI; TR_TENSOR_DIAGONAL_HOST_XOR_BIT_SLOT]);;

let TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) x v.
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N
     ==> ((!p. p IN tr_tensor_diagonal_scale_pid s
               ==> tr_tensor_diagonal_host_net_check s h N p (x p) (tr_tensor_diagonal_host_star s v p)) <=>
          (!p t i. p IN tr_tensor_diagonal_scale_pid s /\ t <= tr_tensor_diagonal_host_net_depth N /\
                   i < 2 EXP h
                   ==> v p t i = tr_tensor_diagonal_host_net_trace s h N x p t i))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "net") THEN
  USE_THEN "net" (LABEL_TAC "dir" o CONJUNCT1 o REWRITE_RULE[tr_tensor_diagonal_host_net]) THEN
  SUBGOAL_THEN
   `!p. p IN tr_tensor_diagonal_scale_pid s
        ==> tr_tensor_diagonal_host_net_check s h (N:(A)tr_tensor_diagonal_host_net) p
              ((x:(num->bool)->num->A) p)
              (tr_tensor_diagonal_host_star s (tr_tensor_diagonal_host_net_trace s h N x) p)`
  (LABEL_TAC "T") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CHECK];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "H") THEN
    SUBGOAL_THEN
     `!t. t <= tr_tensor_diagonal_host_net_depth N
          ==> !p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP h
                    ==> (v:(num->bool)->num->num->A) p t i = tr_tensor_diagonal_host_net_trace s h N x p t i`
     (fun th -> MESON_TAC[th]) THEN
    INDUCT_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_host_net_check; tr_tensor_diagonal_host_star;
       TR_TENSOR_DIAGONAL_HOST_LOOK_NONE];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(LABEL_TAC "IH")] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `h:num`;
                    `tr_tensor_diagonal_host_net_dir (N:(A)tr_tensor_diagonal_host_net) t`;
                    `i:num`; `p:num->bool`] TR_TENSOR_DIAGONAL_HNET_PI) THEN
      USE_THEN "dir" (fun th -> ASM_SIMP_TAC[]) THEN STRIP_TAC THEN
      USE_THEN "H" (MP_TAC o C MATCH_MP (ASSUME `p IN tr_tensor_diagonal_scale_pid s`)) THEN
      USE_THEN "T" (MP_TAC o C MATCH_MP (ASSUME `p IN tr_tensor_diagonal_scale_pid s`)) THEN
      REWRITE_TAC[tr_tensor_diagonal_host_net_check; tr_tensor_diagonal_host_star;
                  TR_TENSOR_DIAGONAL_HOST_LOOK_NONE; ADD1] THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(LABEL_TAC "A") THEN X_GEN_TAC `p:num->bool` THEN DISCH_TAC THEN
    USE_THEN "T" (MP_TAC o C MATCH_MP (ASSUME `p IN tr_tensor_diagonal_scale_pid s`)) THEN
    REWRITE_TAC[tr_tensor_diagonal_host_net_check; tr_tensor_diagonal_host_star;
                TR_TENSOR_DIAGONAL_HOST_LOOK_NONE] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_PI]]);;

let tr_tensor_diagonal_host_net_last = new_definition
 `tr_tensor_diagonal_host_net_last (N:(A)tr_tensor_diagonal_host_net) (v:num->num->A) =
    v (tr_tensor_diagonal_host_net_depth N)`;;

let TR_TENSOR_DIAGONAL_HOST_NET_LAST_TRACE = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) x p i.
     i < 2 EXP h
     ==> tr_tensor_diagonal_host_net_last N (tr_tensor_diagonal_host_net_trace s h N x p) i =
         tr_tensor_diagonal_host_net_output N (tr_tensor_diagonal_host_flatten s h x)
           (tr_tensor_diagonal_host_slot s h (p,i))`,
  SIMP_TAC[tr_tensor_diagonal_host_net_last; tr_tensor_diagonal_host_net_output;
           TR_TENSOR_DIAGONAL_HNET_TRACE_APPLY; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Verification costs.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_net_test_cost = new_definition
 `tr_tensor_diagonal_host_net_test_cost h (N:(A)tr_tensor_diagonal_host_net)
                (c:diagonal_codec) k j =
    2 EXP h * (tr_tensor_diagonal_codec_len c * (k + k + 2) + 1) +
    tr_tensor_diagonal_host_net_depth N *
      (2 EXP h * (tr_tensor_diagonal_codec_len c * (k + j + 2) + 1) + 1) + 1`;;

let TR_TENSOR_DIAGONAL_HOST_NET_FAST_TRACE = prove
 (`!h (N:(A)tr_tensor_diagonal_host_net) (c:diagonal_codec) w k.
     tr_tensor_diagonal_codec c /\ tr_tensor_diagonal_codec_fast c w k
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_host_net_trace_codec h N c) w
           ((tr_tensor_diagonal_host_net_depth N + 1) * (2 EXP h * (k + 1) + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_net_trace_codec] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_FAST_PI_FIN; TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC;
    tr_tensor_diagonal_host_block_codec]);;

let tr_tensor_diagonal_host_net_quick = new_definition
 `tr_tensor_diagonal_host_net_quick s h (N:(A)tr_tensor_diagonal_host_net)
                (c:diagonal_codec) w (U:X->bool) S (p:X->num->bool) k j <=>
    !t i f g.
      t < tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h /\
      (!x. x IN U ==> f x IN tr_tensor_diagonal_codec_dom c /\ g x IN tr_tensor_diagonal_codec_dom c) /\
      tr_tensor_diagonal_codec_easy c w U S k f /\ tr_tensor_diagonal_codec_easy c w U S k g
      ==> tr_tensor_diagonal_codec_easy c w U S j
            (\x. tr_tensor_diagonal_host_net_upd N t (tr_tensor_diagonal_host_slot s h (p x,i))
                   (f x) (g x))`;;

let TR_TENSOR_DIAGONAL_HNET_NONE_DIR = prove
 (`!s. (NONE:num option) IN tr_tensor_diagonal_host_dir s`,
  REWRITE_TAC[tr_tensor_diagonal_host_dir; IN_INSERT]);;

let TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY = prove
 (`!h (N:(A)tr_tensor_diagonal_host_net) (c:diagonal_codec) w (U:X->bool) S k z t i.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_net_trace_codec h N c) w U S k z /\
     t <= tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h
     ==> tr_tensor_diagonal_codec_easy c w U S k (\a. z a t i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_trace_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF;
              IN_ELIM_THM; tr_tensor_diagonal_host_block_codec] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY_DOM = prove
 (`!h (N:(A)tr_tensor_diagonal_host_net) (c:diagonal_codec) y t i.
     tr_tensor_diagonal_codec c /\
     y IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_net_trace_codec h N c) /\
     t <= tr_tensor_diagonal_host_net_depth N /\ i < 2 EXP h
     ==> y t i IN tr_tensor_diagonal_codec_dom c`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_NET_TRACE_CODEC; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_HNET_BLOCK_ENTRY = prove
 (`!h (c:diagonal_codec) w (U:X->bool) S k z i.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_block_codec h c) w U S k z /\ i < 2 EXP h
     ==> tr_tensor_diagonal_codec_easy c w U S k (\a. z a i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_block_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF]);;

let TR_TENSOR_DIAGONAL_HNET_BLOCK_ENTRY_DOM = prove
 (`!h (c:diagonal_codec) y i.
     tr_tensor_diagonal_codec c /\ y IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_block_codec h c) /\
     i < 2 EXP h
     ==> y i IN tr_tensor_diagonal_codec_dom c`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; IN_CARTESIAN_PRODUCT]);;

let TR_TENSOR_DIAGONAL_HOST_NET_TEST = prove
 (`!s h (N:(A)tr_tensor_diagonal_host_net) (c:diagonal_codec) w (U:X->bool) S
    p k j x (v:X->num option->num->num->A).
     tr_tensor_diagonal_host_net (tr_tensor_diagonal_scale_L s + h) N /\
     tr_tensor_diagonal_codec c /\
     (!t i y1 y2. t < tr_tensor_diagonal_host_net_depth N /\
                  y1 IN tr_tensor_diagonal_codec_dom c /\ y2 IN tr_tensor_diagonal_codec_dom c
                  ==> tr_tensor_diagonal_host_net_upd N t i y1 y2 IN tr_tensor_diagonal_codec_dom c) /\
     tr_tensor_diagonal_host_net_quick s h N c w U S p k j /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_block_codec h c) w U S k x /\
     (!d. d IN tr_tensor_diagonal_host_dir s
          ==> tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_net_trace_codec h N c) w U S k
                (\a. v a d)) /\
     (!a. a IN U ==> x a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_block_codec h c)) /\
     (!a d. a IN U /\ d IN tr_tensor_diagonal_host_dir s
            ==> v a d IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_net_trace_codec h N c))
     ==> tr_tensor_diagonal_bit w U S (tr_tensor_diagonal_host_net_test_cost h N c k j)
           (\a. tr_tensor_diagonal_host_net_check s h N (p a) (x a) (v a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_net] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "dir") (K ALL_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cod") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "upd") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "quick" o REWRITE_RULE[tr_tensor_diagonal_host_net_quick]) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ev") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tx") (LABEL_TAC "tv")) THEN
  SUBGOAL_THEN
   `!d t i. d IN tr_tensor_diagonal_host_dir s /\ t <= tr_tensor_diagonal_host_net_depth (N:(A)tr_tensor_diagonal_host_net) /\ i < 2 EXP h
            ==> tr_tensor_diagonal_codec_easy (c:diagonal_codec) w (U:X->bool) S k
                  (\a. (v:X->num option->num->num->A) a d t i)`
  (LABEL_TAC "E1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [`h:num`; `N:(A)tr_tensor_diagonal_host_net`]
      TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 2 EXP h ==> tr_tensor_diagonal_codec_easy (c:diagonal_codec) w (U:X->bool) S k
                                    (\a. (x:X->num->A) a i)`
  (LABEL_TAC "E2") THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_host_block_codec; TR_TENSOR_DIAGONAL_CODEC_EASY_PI_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a d t i. a IN (U:X->bool) /\ d IN tr_tensor_diagonal_host_dir s /\ t <= tr_tensor_diagonal_host_net_depth (N:(A)tr_tensor_diagonal_host_net) /\
              i < 2 EXP h
              ==> (v:X->num option->num->num->A) a d t i IN
                  tr_tensor_diagonal_codec_dom (c:diagonal_codec)` (LABEL_TAC "T1") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!a i. a IN (U:X->bool) /\ i < 2 EXP h
                     ==> (x:X->num->A) a i IN tr_tensor_diagonal_codec_dom (c:diagonal_codec)`
  (LABEL_TAC "T2") THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_BLOCK_CODEC; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_check; tr_tensor_diagonal_host_net_test_cost] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN; TR_TENSOR_DIAGONAL_CODEC_EASY_EQ;
      TR_TENSOR_DIAGONAL_HNET_NONE_DIR; LE_0];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC
   `\a:X. !t. t < tr_tensor_diagonal_host_net_depth (N:(A)tr_tensor_diagonal_host_net)
              ==> !i. i < 2 EXP h
                      ==> (v:X->num option->num->num->A) a NONE (t + 1) i =
                          tr_tensor_diagonal_host_net_upd N t (tr_tensor_diagonal_host_slot s h (p a,i))
                            (v a NONE t i)
                            (v a (FST (tr_tensor_diagonal_host_partner_index s h (tr_tensor_diagonal_host_net_dir N t) i)) t
                               (SND (tr_tensor_diagonal_host_partner_index s h (tr_tensor_diagonal_host_net_dir N t) i)))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[] THEN MESON_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN THEN REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN
    DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN THEN REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
  MP_TAC(SPECL [`s:tr_tensor_diagonal_scale`; `h:num`;
                `tr_tensor_diagonal_host_net_dir (N:(A)tr_tensor_diagonal_host_net) t`;
                `i:num`; `ARB:num->bool`] TR_TENSOR_DIAGONAL_HNET_PI) THEN
  USE_THEN "dir" (fun th -> ASM_SIMP_TAC[]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `t + 1 <= tr_tensor_diagonal_host_net_depth (N:(A)tr_tensor_diagonal_host_net) /\
                t <= tr_tensor_diagonal_host_net_depth N` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_EASY_EQ; TR_TENSOR_DIAGONAL_HNET_NONE_DIR]);;

(* ------------------------------------------------------------------------- *)
(* Sorting.                                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_sorter = new_definition
 `tr_tensor_diagonal_host_sorter (le:A->A->bool) b =
    tr_tensor_diagonal_host_mk_net (LENGTH (tr_batcher_layers b))
      (\t. FST (EL t (tr_batcher_layers b)))
      (\t i x y. if tr_batcher_layer_min_sel (EL t (tr_batcher_layers b)) i
                 then (if le x y then x else y) else (if le x y then y else x))
      (\x t. tr_batcher_logbook le b x t)`;;

let TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS = prove
 (`!(le:A->A->bool) b.
     tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_sorter le b) = LENGTH (tr_batcher_layers b) /\
     (!t. tr_tensor_diagonal_host_net_dir (tr_tensor_diagonal_host_sorter le b) t =
          FST (EL t (tr_batcher_layers b))) /\
     (!t i x y. tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_sorter le b) t i x y =
                if tr_batcher_layer_min_sel (EL t (tr_batcher_layers b)) i
                then (if le x y then x else y) else (if le x y then y else x)) /\
     (!x t. tr_tensor_diagonal_host_net_run (tr_tensor_diagonal_host_sorter le b) x t =
            tr_batcher_logbook le b x t)`,
  REWRITE_TAC[tr_tensor_diagonal_host_sorter; tr_tensor_diagonal_host_net_depth; tr_tensor_diagonal_host_net_dir;
              tr_tensor_diagonal_host_net_upd; tr_tensor_diagonal_host_net_run]);;

(* The sorter is a network on b bits, its update keeps one of its            *)
(* arguments.                                                                *)

let TR_TENSOR_DIAGONAL_HOST_SORTER_NET = prove
 (`!(le:A->A->bool) b. tr_tensor_diagonal_host_net b (tr_tensor_diagonal_host_sorter le b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_net; TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS;
    TR_BATCHER_LAYERS_LT; TR_BATCHER_LOGBOOK_FIRST; GSYM ADD1; TR_BATCHER_LOGBOOK_SUCC;
    tr_batcher_advance]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_UPD = prove
 (`!(le:A->A->bool) b t i x y.
     tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_sorter le b) t i x y = x \/
     tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_sorter le b) t i x y = y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_OUTPUT = prove
 (`!(le:A->A->bool) b x.
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> !i. i < 2 EXP b
             ==> tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x i =
                 tr_batcher_sort le b T x i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_output; TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS] THEN
  MATCH_MP_TAC TR_BATCHER_LOGBOOK_LAST THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_DEPTH = prove
 (`!(le:A->A->bool) b.
     tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_sorter le b) <= b EXP 2`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS; TR_BATCHER_LENGTH_LAYERS]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_MONOTONE = prove
 (`!(le:A->A->bool) b x.
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> !i j. i <= j /\ j < 2 EXP b
               ==> le (tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x i)
                      (tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x j)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SORTER_OUTPUT; TR_BATCHER_SORT_MONOTONE]);;

let TR_TENSOR_DIAGONAL_HNET_ISUM_PERMUTE = prove
 (`!(f:A->int) p s. p permutes s ==> isum s f = isum s (f o p)`,
  REWRITE_TAC[isum] THEN MATCH_MP_TAC ITERATE_PERMUTE THEN REWRITE_TAC[MONOIDAL_INT_ADD]);;

let TR_TENSOR_DIAGONAL_HNET_SORTER_PERM = prove
 (`!(le:A->A->bool) b x.
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> ?p. p permutes {i:num | i < 2 EXP b} /\
             !i. i < 2 EXP b
                 ==> tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x i = x (p i)`,
  ASM_SMT_TAC[TR_BATCHER_SORT_PERM; TR_TENSOR_DIAGONAL_HOST_SORTER_OUTPUT]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_SUM = prove
 (`!(le:A->A->bool) b x (f:A->int).
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> isum {i:num | i < 2 EXP b}
           (\i. f (tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x i)) =
         isum {i:num | i < 2 EXP b} (\i. f (x i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`b:num`; `x:num->A`] o MATCH_MP TR_TENSOR_DIAGONAL_HNET_SORTER_PERM) THEN
  ASM_SMT_TAC[ISUM_EQ; o_THM; TR_TENSOR_DIAGONAL_HNET_ISUM_PERMUTE]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_EQ_IFF = prove
 (`!(le:A->A->bool) b x.
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> ((!i. i < 2 EXP b
               ==> tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_sorter le b) x i = x i) <=>
          (!i j. i <= j /\ j < 2 EXP b ==> le (x i) (x j)))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SORTER_MONOTONE; TR_TENSOR_DIAGONAL_HOST_SORTER_OUTPUT;
    TR_BATCHER_SORT_EQ_SELF]);;

let TR_TENSOR_DIAGONAL_HOST_SORTER_QUICK = prove
 (`!s h (le:A->A->bool) (c:diagonal_codec) w (U:X->bool) S p k j.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p /\
     (!x y. (!a. a IN U ==> x a IN tr_tensor_diagonal_codec_dom c /\ y a IN tr_tensor_diagonal_codec_dom c) /\
            tr_tensor_diagonal_codec_easy c w U S k x /\ tr_tensor_diagonal_codec_easy c w U S k y
            ==> tr_tensor_diagonal_bit w U S j (\a. le (x a) (y a)))
     ==> tr_tensor_diagonal_host_net_quick s h
           (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) c w U S p k
           (4 * k + j + 3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hle")) THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_quick; TR_TENSOR_DIAGONAL_HNET_SORTER_PARTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `l = EL t (tr_batcher_layers (tr_tensor_diagonal_scale_L s + h))` THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_CONGR THEN
  EXISTS_TAC `\a:X. if (tr_batcher_layer_min_sel l (tr_tensor_diagonal_host_slot s h (p a,i)) <=>
                        (le:A->A->bool) (f a) (g a))
                    then f a else g a` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_MONO THEN
    EXISTS_TAC `((k + k + 1) + j + 1) + k + k + 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_ITE THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_BIT_EQ;
        tr_batcher_layer_min_sel; TR_TENSOR_DIAGONAL_HOST_BIT_SLOT];
        ARITH_TAC];
    ASM_SMT_TAC[]]);;

let tr_tensor_diagonal_host_check_sorted = new_definition
 `tr_tensor_diagonal_host_check_sorted s h (le:A->A->bool) p (x:num->A)
                (v:num option->num->num->A) <=>
    tr_tensor_diagonal_host_net_check s h
      (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) p x v /\
    (!i. i < 2 EXP h
         ==> tr_tensor_diagonal_host_net_last
               (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) (v NONE) i = x i)`;;

let TR_TENSOR_DIAGONAL_HOST_CHECK_SORTED_IFF = prove
 (`!s h (le:A->A->bool) x v.
     (!a1 a2. le a1 a2 \/ le a2 a1) /\ (!a1 a2 a3. le a1 a2 /\ le a2 a3 ==> le a1 a3) /\
     (!a1 a2. le a1 a2 /\ le a2 a1 ==> a1 = a2)
     ==> ((!p. p IN tr_tensor_diagonal_scale_pid s
               ==> tr_tensor_diagonal_host_check_sorted s h le p (x p) (tr_tensor_diagonal_host_star s v p)) <=>
          (!p t i. p IN tr_tensor_diagonal_scale_pid s /\
                   t <= tr_tensor_diagonal_host_net_depth
                          (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) /\
                   i < 2 EXP h
                   ==> v p t i =
                       tr_tensor_diagonal_host_net_trace s h
                         (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) x p t i) /\
          (!i j. i <= j /\ j < 2 EXP (tr_tensor_diagonal_scale_L s + h)
                 ==> le (tr_tensor_diagonal_host_flatten s h x i) (tr_tensor_diagonal_host_flatten s h x j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[tr_tensor_diagonal_host_check_sorted; TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
    FORALL_AND_THM; TR_TENSOR_DIAGONAL_HOST_NET_CHECK_IFF; TR_TENSOR_DIAGONAL_HOST_SORTER_NET] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_star; TR_TENSOR_DIAGONAL_HOST_LOOK_NONE] THEN
  SUBGOAL_THEN
   `!p i. p IN tr_tensor_diagonal_scale_pid s /\ i < 2 EXP h
          ==> (tr_tensor_diagonal_host_net_last
                 (tr_tensor_diagonal_host_sorter (le:A->A->bool) (tr_tensor_diagonal_scale_L s + h))
                 ((v:(num->bool)->num->num->A) p) i = (x:(num->bool)->num->A) p i <=>
               tr_tensor_diagonal_host_net_output
                 (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h))
                 (tr_tensor_diagonal_host_flatten s h x) (tr_tensor_diagonal_host_slot s h (p,i)) =
               tr_tensor_diagonal_host_flatten s h x (tr_tensor_diagonal_host_slot s h (p,i)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_FLATTEN_SLOT;
      tr_tensor_diagonal_host_net_last; LE_REFL; TR_TENSOR_DIAGONAL_HNET_TRACE_APPLY;
      tr_tensor_diagonal_host_net_output];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `!y. y < 2 EXP (tr_tensor_diagonal_scale_L s + h)
        ==> tr_tensor_diagonal_host_net_output
              (tr_tensor_diagonal_host_sorter (le:A->A->bool) (tr_tensor_diagonal_scale_L s + h))
              (tr_tensor_diagonal_host_flatten s h (x:(num->bool)->num->A)) y =
            tr_tensor_diagonal_host_flatten s h x y` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `y:num` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_HOST_SLOT) THEN
      REWRITE_TAC[BIJ; SURJ; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SLOT_LT]];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_SORTER_EQ_IFF THEN ASM_REWRITE_TAC[]]);;

let TR_TENSOR_DIAGONAL_HOST_TEST_SORTED = prove
 (`!s h (le:A->A->bool) (c:diagonal_codec) w (U:X->bool) S
    p k j x (v:X->num option->num->num->A).
     tr_tensor_diagonal_codec c /\
     tr_tensor_diagonal_host_net_quick s h
       (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) c w U S p k j /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_host_block_codec h c) w U S k x /\
     (!d. d IN tr_tensor_diagonal_host_dir s
          ==> tr_tensor_diagonal_codec_easy
                (tr_tensor_diagonal_host_net_trace_codec h
                   (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) c)
                w U S k (\a. v a d)) /\
     (!a. a IN U ==> x a IN tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_host_block_codec h c)) /\
     (!a d. a IN U /\ d IN tr_tensor_diagonal_host_dir s
            ==> v a d IN tr_tensor_diagonal_codec_dom
                  (tr_tensor_diagonal_host_net_trace_codec h
                     (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) c))
     ==> tr_tensor_diagonal_bit w U S
           (tr_tensor_diagonal_host_net_test_cost h
              (tr_tensor_diagonal_host_sorter le (tr_tensor_diagonal_scale_L s + h)) c k j +
            2 EXP h * (tr_tensor_diagonal_codec_len c * (k + k + 2) + 1) + 1)
           (\a. tr_tensor_diagonal_host_check_sorted s h le (p a) (x a) (v a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_check_sorted] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_AND THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_NET_TEST THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_SORTER_NET; TR_TENSOR_DIAGONAL_HOST_SORTER_UPD];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN THEN REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_last] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_EQ THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`h:num`; `tr_tensor_diagonal_host_sorter (le:A->A->bool) (tr_tensor_diagonal_scale_L s + h)`]
                   TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY) THEN
    ASM_SIMP_TAC[LE_REFL; TR_TENSOR_DIAGONAL_HNET_NONE_DIR];
    MATCH_MP_TAC(ISPECL [`h:num`] TR_TENSOR_DIAGONAL_HNET_BLOCK_ENTRY) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_TRACE_ENTRY_DOM; TR_TENSOR_DIAGONAL_HNET_NONE_DIR;
      TR_TENSOR_DIAGONAL_HNET_BLOCK_ENTRY_DOM]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic shift.                                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_host_prev = new_definition
 `tr_tensor_diagonal_host_prev n i = if i = 0 then n - 1 else i - 1`;;

(* A borrow enters bit j when all lower bits are 0.                          *)

let tr_tensor_diagonal_host_shift_owe = new_definition
 `tr_tensor_diagonal_host_shift_owe x j <=> !t. t < j ==> ~ODD(x DIV 2 EXP t)`;;

(* The position read after t layers.                                         *)

let tr_tensor_diagonal_host_shift_source = new_definition
 `tr_tensor_diagonal_host_shift_source b t i =
    nsum {j:num | j < b}
      (\j. if ~(ODD(i DIV 2 EXP j) <=> j < t /\ tr_tensor_diagonal_host_shift_owe i j)
           then 2 EXP j else 0)`;;

let TR_TENSOR_DIAGONAL_HNET_SOURCE = prove
 (`!b t i. tr_tensor_diagonal_host_shift_source b t i < 2 EXP b /\
           !j. ODD(tr_tensor_diagonal_host_shift_source b t i DIV 2 EXP j) <=>
               j < b /\ ~(ODD(i DIV 2 EXP j) <=> j < t /\ tr_tensor_diagonal_host_shift_owe i j)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_shift_source; TR_TENSOR_DIAGONAL_HNET_BIN]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_ZERO = prove
 (`!b i. i < 2 EXP b ==> tr_tensor_diagonal_host_shift_source b 0 i = i`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HOST_POS_EXT; TR_TENSOR_DIAGONAL_HNET_SOURCE]);;

let TR_TENSOR_DIAGONAL_HNET_BIT_MOD = prove
 (`!x j t. t < j ==> (ODD((x MOD 2 EXP j) DIV 2 EXP t) <=> ODD(x DIV 2 EXP t))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT]);;

let TR_TENSOR_DIAGONAL_HNET_POW_BITS = prove
 (`!b t. t < b ==> ~ODD(2 EXP b DIV 2 EXP t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `1`; `b:num`; `t:num`] TR_TENSOR_DIAGONAL_HNET_BIT_SPLIT) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; MULT_CLAUSES; EXP_LT_0; ARITH_EQ; DIV_0; ODD]);;

let TR_TENSOR_DIAGONAL_HNET_OWE_MOD = prove
 (`!x j. tr_tensor_diagonal_host_shift_owe x j <=> x MOD 2 EXP j = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_shift_owe] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_POS_EXT THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_MOD; EXP_LT_0];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BIT_MOD]]);;

let TR_TENSOR_DIAGONAL_HNET_OWE_ZERO = prove
 (`!j. tr_tensor_diagonal_host_shift_owe 0 j`,
  REWRITE_TAC[tr_tensor_diagonal_host_shift_owe; DIV_0; ODD]);;

let TR_TENSOR_DIAGONAL_HNET_OWE_POW = prove
 (`!b j. j <= b ==> tr_tensor_diagonal_host_shift_owe (2 EXP b) j`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_shift_owe; TR_TENSOR_DIAGONAL_HNET_POW_BITS]);;

let TR_TENSOR_DIAGONAL_HNET_BORROW = prove
 (`!x j. 0 < x
         ==> (ODD((x - 1) DIV 2 EXP j) <=>
              ~(ODD(x DIV 2 EXP j) <=> tr_tensor_diagonal_host_shift_owe x j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_OWE_MOD] THEN
  MP_TAC(MATCH_MP (ARITH_RULE `~(n = 0) ==> 1 <= n`)
         (SPEC `j:num` EXP_2_NE_0)) THEN
  MP_TAC(SPECL [`x:num`; `2 EXP j`] DIVISION) THEN REWRITE_TAC[EXP_2_NE_0] THEN
  ABBREV_TAC `q = x DIV 2 EXP j` THEN ABBREV_TAC `r = x MOD 2 EXP j` THEN
  ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THENL
   [ASM_CASES_TAC `q = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `?m. q = m + 1` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `q - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x - 1) DIV 2 EXP j = m` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `2 EXP j - 1` THEN ASM_ARITH_TAC;
      REWRITE_TAC[ODD_ADD; ARITH]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x - 1) DIV 2 EXP j = q` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `r - 1` THEN ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_LAST = prove
 (`!b i. i < 2 EXP b
         ==> tr_tensor_diagonal_host_shift_source b b i = tr_tensor_diagonal_host_prev (2 EXP b) i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_host_prev] THEN
  MP_TAC(SPEC `b:num` EXP_2_NE_0) THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_POS_EXT THEN EXISTS_TAC `b:num` THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_SOURCE] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_BORROW; LT_NZ; TR_TENSOR_DIAGONAL_HNET_POW_BITS;
    TR_TENSOR_DIAGONAL_HNET_OWE_POW; LT_IMP_LE; TR_TENSOR_DIAGONAL_HNET_OWE_ZERO; DIV_0; ODD]);;

let TR_TENSOR_DIAGONAL_HNET_OWE_PARTNER = prove
 (`!t i j. j <= t
           ==> (tr_tensor_diagonal_host_shift_owe (tr_batcher_partner t i) j <=>
                tr_tensor_diagonal_host_shift_owe i j)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_shift_owe; TR_TENSOR_DIAGONAL_HOST_XOR_BIT_BIT]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_SUCC = prove
 (`!b t i. t < b /\ i < 2 EXP b
           ==> tr_tensor_diagonal_host_shift_source b (t + 1) i =
               if tr_tensor_diagonal_host_shift_owe i t
               then tr_tensor_diagonal_host_shift_source b t (tr_batcher_partner t i)
               else tr_tensor_diagonal_host_shift_source b t i`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_HOST_POS_EXT THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_SOURCE;
    TR_TENSOR_DIAGONAL_HOST_XOR_BIT_BIT; TR_TENSOR_DIAGONAL_HNET_OWE_PARTNER]);;

let tr_tensor_diagonal_host_shift = new_definition
 `tr_tensor_diagonal_host_shift b =
    tr_tensor_diagonal_host_mk_net b (\t. t)
      (\t i (a:A) y. if tr_tensor_diagonal_host_shift_owe i t then y else a)
      (\x t i. x (tr_tensor_diagonal_host_shift_source b t i))`;;

let TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS = prove
 (`!b. tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_shift b:(A)tr_tensor_diagonal_host_net) = b /\
       (!t. tr_tensor_diagonal_host_net_dir (tr_tensor_diagonal_host_shift b:(A)tr_tensor_diagonal_host_net) t = t) /\
       (!t i (x:A) y. tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_shift b) t i x y =
                      if tr_tensor_diagonal_host_shift_owe i t then y else x) /\
       (!(x:num->A) t i. tr_tensor_diagonal_host_net_run (tr_tensor_diagonal_host_shift b) x t i =
                         x (tr_tensor_diagonal_host_shift_source b t i))`,
  REWRITE_TAC[tr_tensor_diagonal_host_shift; tr_tensor_diagonal_host_net_depth; tr_tensor_diagonal_host_net_dir;
              tr_tensor_diagonal_host_net_upd; tr_tensor_diagonal_host_net_run]);;

(* The shift is a network on b bits, its update keeps one of its arguments. *)

let TR_TENSOR_DIAGONAL_HOST_SHIFT_NET = prove
 (`!b. tr_tensor_diagonal_host_net b (tr_tensor_diagonal_host_shift b:(A)tr_tensor_diagonal_host_net)`,
  ASM_SMT_TAC[tr_tensor_diagonal_host_net; TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS;
    TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_ZERO; TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_SUCC]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_UPD = prove
 (`!b t i (x:A) y.
     tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_shift b) t i x y = x \/
     tr_tensor_diagonal_host_net_upd (tr_tensor_diagonal_host_shift b) t i x y = y`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_DEPTH = prove
 (`!b. tr_tensor_diagonal_host_net_depth (tr_tensor_diagonal_host_shift b:(A)tr_tensor_diagonal_host_net) = b`,
  REWRITE_TAC[TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_OUTPUT = prove
 (`!b (x:num->A) i.
     i < 2 EXP b
     ==> tr_tensor_diagonal_host_net_output (tr_tensor_diagonal_host_shift b) x i =
         x (tr_tensor_diagonal_host_prev (2 EXP b) i)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_host_net_output; TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS;
    TR_TENSOR_DIAGONAL_HOST_SHIFT_SOURCE_LAST]);;

let TR_TENSOR_DIAGONAL_HOST_TEST_OWE = prove
 (`!s h w (U:X->bool) S k (p:X->num->bool) i t.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p /\ i < 2 EXP h
     ==> tr_tensor_diagonal_bit w U S (t * (k + 2))
           (\a. tr_tensor_diagonal_host_shift_owe (tr_tensor_diagonal_host_slot s h (p a,i)) t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_diagonal_host_shift_owe;
    ARITH_RULE `k + 2 = (k + 1) + 1`; TR_TENSOR_DIAGONAL_HOST_TEST_ALL_FIN;
    TR_TENSOR_DIAGONAL_BIT_NOT; TR_TENSOR_DIAGONAL_HOST_BIT_SLOT]);;

let TR_TENSOR_DIAGONAL_HOST_SHIFT_QUICK = prove
 (`!s h (c:diagonal_codec) w (U:X->bool) S p k.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p
     ==> tr_tensor_diagonal_host_net_quick s h
           (tr_tensor_diagonal_host_shift (tr_tensor_diagonal_scale_L s + h)) c w U S p k
           ((tr_tensor_diagonal_scale_L s + h) * (k + 2) + k + k + 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_host_net_quick; TR_TENSOR_DIAGONAL_HNET_SHIFT_PARTS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_EASY_ITE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_MONO THEN EXISTS_TAC `t * (k + 2)` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_TEST_OWE; LE_MULT_RCANCEL; LT_IMP_LE]);;

let TR_TENSOR_DIAGONAL_HOST_TEST_SLOT_ZERO = prove
 (`!s h w (U:X->bool) S k (p:X->num->bool) i.
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_scale_pid_codec s) w U S k p /\ i < 2 EXP h
     ==> tr_tensor_diagonal_bit w U S ((tr_tensor_diagonal_scale_L s + h) * (k + 2))
           (\a. tr_tensor_diagonal_host_slot s h (p a,i) = 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_BIT_CONGR THEN
  EXISTS_TAC `\a:X. tr_tensor_diagonal_host_shift_owe
                      (tr_tensor_diagonal_host_slot s h ((p:X->num->bool) a,i))
                      (tr_tensor_diagonal_scale_L s + h)` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_HOST_TEST_OWE] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_HNET_OWE_MOD; MOD_LT; TR_TENSOR_DIAGONAL_HOST_SLOT_LT]);;
