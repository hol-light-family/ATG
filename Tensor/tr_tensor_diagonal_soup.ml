(* ------------------------------------------------------------------------- *)
(* The two description formats for scalar expressions in the diagonal:       *)
(* Host (contraction with a uniform tensor at each processor of a hypercube, *)
(* weighted sum over pins) and Soup (weighted enumeration of multisets of    *)
(* rows subject to additive global charge constraints), with their values at *)
(* an input (tr_tensor_diagonal_host_val, tr_tensor_diagonal_soup_val).      *)
(*                                                                           *)
(* Encoding:                                                                 *)
(* - Multisets are count functions                                           *)
(*   (Tensor/tr_tensor_diagonal_grammar_socket.ml).                          *)
(* - A soup is a record over a row type R, a coordinate type C and a key     *)
(*   type K (type (R,C,K)tr_tensor_diagonal_soup), with the rows, the        *)
(*   coordinates and the keys as finite sets tr_tensor_diagonal_soup_Row,    *)
(*   tr_tensor_diagonal_soup_Coord, tr_tensor_diagonal_soup_Key (capital     *)
(*   letters: tr_tensor_diagonal_soup_key is the key of a row) and the       *)
(*   conditions in the validity predicate tr_tensor_diagonal_soup S. The     *)
(*   scale only enters through the inputs, so the record does not carry it.  *)
(* - tr_tensor_diagonal_soup_valid, _config, _val and _pin_counts take the   *)
(*   scale; tr_tensor_diagonal_soup_valid requires the multiset to be over   *)
(*   tr_tensor_diagonal_soup_Row S and quantifies the charge condition over  *)
(*   tr_tensor_diagonal_soup_Coord S; tr_tensor_diagonal_soup_sparsity       *)
(*   counts coordinates in tr_tensor_diagonal_soup_Coord S.                  *)
(* - Inputs are functions x:(num->bool)->bool (only the values on            *)
(*   tr_tensor_diagonal_scale_pid s matter). Pins are the numbers up to      *)
(*   tr_tensor_diagonal_scale_D s (tr_tensor_diagonal_scale_pin s).          *)
(* - Cables and wirings are sets of EXTENSIONAL functions; the reversal of   *)
(*   an index j is tr_tensor_diagonal_scale_n s - 1 - j. A host has the      *)
(*   type (num->bool)->bool->num->(num->num->bool)->int (no constant);       *)
(*   tr_tensor_diagonal_host_pin_counts and tr_tensor_diagonal_host_val      *)
(*   take the scale.                                                         *)
(* - The sets of multisets of bounded cardinality over a finite set are      *)
(*   finite, with a bound for their number:                                  *)
(*   TR_TENSOR_DIAGONAL_MULTISET_FINITE_OF_CARD_BOUND and, with the bound,   *)
(*   the lemma TR_TENSOR_DIAGONAL_SOUPL_MSET_BOUND.                          *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 42 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/isum.ml";;
needs "Tensor/tr_tensor_diagonal_scale.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_socket.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Multisets of bounded cardinality.                                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET = prove
 (`!(m:A->num) S. FINITE S /\ tr_tensor_diagonal_msupp m SUBSET S ==> tr_tensor_diagonal_mcard m = nsum S m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_mcard] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NSUM_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_SOUPL_MCARD_EQ_0 = prove
 (`!X (m:A->num). tr_tensor_diagonal_multiset X m /\ tr_tensor_diagonal_mcard m = 0
                  ==> m = tr_tensor_diagonal_mempty`,
  REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_mcard] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `nsum (tr_tensor_diagonal_msupp m) (m:A->num) = 0` THEN
  ASM_SIMP_TAC[NSUM_EQ_0_IFF; tr_tensor_diagonal_msupp; IN_ELIM_THM; FUN_EQ_THM;
    tr_tensor_diagonal_mempty]);;

let TR_TENSOR_DIAGONAL_SOUPL_MCARD_SPLIT = prove
 (`!X (m:A->num) a.
     tr_tensor_diagonal_multiset X m /\ ~(m a = 0)
     ==> a IN X /\
         tr_tensor_diagonal_multiset X (\x. if x = a then m x - 1 else m x) /\
         m = tr_tensor_diagonal_madd (tr_tensor_diagonal_msingle a) (\x. if x = a then m x - 1 else m x) /\
         tr_tensor_diagonal_mcard m = tr_tensor_diagonal_mcard (\x. if x = a then m x - 1 else m x) + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset] THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (\x. if x = a then (m:A->num) x - 1 else m x) SUBSET
                tr_tensor_diagonal_msupp m` ASSUME_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN MESON_TAC[SUB_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN tr_tensor_diagonal_msupp m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_MESON_TAC[FINITE_SUBSET];
    ASM SET_TAC[];
    ASM_SMT_TAC[FUN_EQ_THM; tr_tensor_diagonal_madd; tr_tensor_diagonal_msingle];
    MP_TAC(ISPECL [`\x. if x = a then (m:A->num) x - 1 else m x`; `tr_tensor_diagonal_msupp (m:A->num)`]
      TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET) THEN
    MP_TAC(ISPECL [`m:A->num`; `tr_tensor_diagonal_msupp (m:A->num)`]
      TR_TENSOR_DIAGONAL_SOUPL_MCARD_SUPERSET) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `nsum (tr_tensor_diagonal_msupp m) (m:A->num) =
                  nsum (tr_tensor_diagonal_msupp m) (\x. (if x = a then 1 else 0) +
                                                         (if x = a then m x - 1 else m x))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[NSUM_EQ];
      ASM_SIMP_TAC[NSUM_ADD; NSUM_DELTA] THEN ARITH_TAC]]);;

let TR_TENSOR_DIAGONAL_SOUPL_MSET_BOUND = prove
 (`!(X:A->bool) n. FINITE X
     ==> FINITE {m | tr_tensor_diagonal_multiset X m /\ tr_tensor_diagonal_mcard m <= n} /\
         CARD {m | tr_tensor_diagonal_multiset X m /\ tr_tensor_diagonal_mcard m <= n} <= (CARD X + 1) EXP n`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `{m | tr_tensor_diagonal_multiset (X:A->bool) m /\ tr_tensor_diagonal_mcard m <= 0} SUBSET
                  {tr_tensor_diagonal_mempty}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; LE] THEN
      MESON_TAC[TR_TENSOR_DIAGONAL_SOUPL_MCARD_EQ_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[FINITE_SUBSET; FINITE_SING; CARD_SUBSET; CARD_SING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ABBREV_TAC `Sn = {m | tr_tensor_diagonal_multiset (X:A->bool) m /\ tr_tensor_diagonal_mcard m <= n}` THEN
  ABBREV_TAC
   `Tn = Sn UNION IMAGE (\p. tr_tensor_diagonal_madd (tr_tensor_diagonal_msingle (FST p)) (SND p))
                       ((X:A->bool) CROSS Sn)` THEN
  SUBGOAL_THEN
   `{m | tr_tensor_diagonal_multiset (X:A->bool) m /\ tr_tensor_diagonal_mcard m <= SUC n}
    SUBSET Tn`
  ASSUME_TAC THENL
   [EXPAND_TAC "Tn" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
    X_GEN_TAC `m:A->num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `tr_tensor_diagonal_mcard (m:A->num) <= n` THENL
     [DISJ1_TAC THEN EXPAND_TAC "Sn" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN `?a:A. ~(m a = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_mcard; NSUM_EQ_0];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_SOUPL_MCARD_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "eq") ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `\x. if x = a then (m:A->num) x - 1 else m x`] THEN
    CONJ_TAC THENL [USE_THEN "eq" ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Sn" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Tn:(A->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Tn" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_CROSS]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (Tn:(A->num)->bool)` THEN ASM_SIMP_TAC[CARD_SUBSET] THEN
  EXPAND_TAC "Tn" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION_LE o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_LE o rand o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS] THEN
  MATCH_MP_TAC(ARITH_RULE `s + t <= c ==> i <= t ==> s + i <= c`) THEN
  SUBGOAL_THEN `CARD(Sn:(A->num)->bool) + CARD(X:A->bool) * CARD Sn = (CARD X + 1) * CARD Sn`
  SUBST1_TAC THENL [REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[LE_REFL]);;

let TR_TENSOR_DIAGONAL_MULTISET_FINITE_OF_CARD_BOUND = prove
 (`!(X:A->bool) n P.
     FINITE X /\ (!m. P m ==> tr_tensor_diagonal_multiset X m /\ tr_tensor_diagonal_mcard m <= n)
     ==> FINITE {m | P m}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SOUPL_MSET_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* Soups.                                                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_soup_INDUCT,tr_tensor_diagonal_soup_RECURSION = define_type
 "tr_tensor_diagonal_soup =
    tr_tensor_diagonal_mk_soup (A->bool) (B->bool) (C->bool) (A->B->int)
      ((num->bool)->bool->B->int) (B->bool) (A->int) (A->int) num (A->C)";;

let tr_tensor_diagonal_soup_Row = define
 `tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = rw`;;

let tr_tensor_diagonal_soup_Coord = define
 `tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = cd`;;

let tr_tensor_diagonal_soup_Key = define
 `tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = ky`;;

let tr_tensor_diagonal_soup_charge = define
 `tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = ch`;;

let tr_tensor_diagonal_soup_ext_charge = define
 `tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = xc`;;

let tr_tensor_diagonal_soup_threshold = define
 `tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = th`;;

let tr_tensor_diagonal_soup_exp = define
 `tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = ex`;;

let tr_tensor_diagonal_soup_weight = define
 `tr_tensor_diagonal_soup_weight (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = wt`;;

let tr_tensor_diagonal_soup_cap = define
 `tr_tensor_diagonal_soup_cap (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = cp`;;

let tr_tensor_diagonal_soup_key = define
 `tr_tensor_diagonal_soup_key (tr_tensor_diagonal_mk_soup (rw:R->bool) (cd:C->bool) (ky:K->bool) ch xc th ex wt cp k) = k`;;

(* The type tr_tensor_diagonal_soup with its type variables R, C, K.         *)
new_type_abbrev("diagonal_soup",`:(R,C,K)tr_tensor_diagonal_soup`);;

let tr_tensor_diagonal_soup = new_definition
 `tr_tensor_diagonal_soup (S:diagonal_soup) <=>
    FINITE (tr_tensor_diagonal_soup_Row S) /\ FINITE (tr_tensor_diagonal_soup_Coord S) /\
    ~(tr_tensor_diagonal_soup_Coord S = {}) /\ FINITE (tr_tensor_diagonal_soup_Key S) /\
    (!r. r IN tr_tensor_diagonal_soup_Row S ==> abs (tr_tensor_diagonal_soup_weight S r) <= &1) /\
    (!r. r IN tr_tensor_diagonal_soup_Row S ==> tr_tensor_diagonal_soup_key S r IN tr_tensor_diagonal_soup_Key S)`;;

let tr_tensor_diagonal_soup_charges = new_definition
 `tr_tensor_diagonal_soup_charges (S:diagonal_soup) m =
    \c. tr_tensor_diagonal_misum m (\r. tr_tensor_diagonal_soup_charge S r c)`;;

let tr_tensor_diagonal_soup_exponent = new_definition
 `tr_tensor_diagonal_soup_exponent (S:diagonal_soup) m =
    tr_tensor_diagonal_misum m (tr_tensor_diagonal_soup_exp S)`;;

let tr_tensor_diagonal_soup_weights = new_definition
 `tr_tensor_diagonal_soup_weights (S:diagonal_soup) m =
    tr_tensor_diagonal_miproduct m (tr_tensor_diagonal_soup_weight S)`;;

let tr_tensor_diagonal_soup_valid = new_definition
 `tr_tensor_diagonal_soup_valid s (S:diagonal_soup) (x:(num->bool)->bool) m <=>
    tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row S) m /\
    tr_tensor_diagonal_mcard m <= tr_tensor_diagonal_soup_cap S /\
    --(&(tr_tensor_diagonal_scale_D s)) <= tr_tensor_diagonal_soup_exponent S m /\
    tr_tensor_diagonal_soup_exponent S m <= &0 /\
    (!c. c IN tr_tensor_diagonal_soup_Coord S
         ==> tr_tensor_diagonal_soup_charges S m c +
             isum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_soup_ext_charge S p (x p) c)
             <= (if tr_tensor_diagonal_soup_threshold S c then &1 else &0))`;;

let tr_tensor_diagonal_soup_config = new_definition
 `tr_tensor_diagonal_soup_config s (S:diagonal_soup) x =
    {m | tr_tensor_diagonal_soup_valid s S x m}`;;

let TR_TENSOR_DIAGONAL_SOUP_CONFIG_FINITE = prove
 (`!s (S:diagonal_soup) x.
     tr_tensor_diagonal_soup S ==> FINITE (tr_tensor_diagonal_soup_config s S x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_soup_config] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_FINITE_OF_CARD_BOUND THEN
  ASM_SMT_TAC[tr_tensor_diagonal_soup; tr_tensor_diagonal_soup_valid]);;

let tr_tensor_diagonal_soup_term = new_definition
 `tr_tensor_diagonal_soup_term (S:diagonal_soup) m =
    &2 zpow tr_tensor_diagonal_soup_exponent S m * real_of_int (tr_tensor_diagonal_soup_weights S m)`;;

let tr_tensor_diagonal_soup_val = new_definition
 `tr_tensor_diagonal_soup_val s (S:diagonal_soup) x =
    sum (tr_tensor_diagonal_soup_config s S x) (tr_tensor_diagonal_soup_term S)`;;

let tr_tensor_diagonal_soup_pin_counts = new_definition
 `tr_tensor_diagonal_soup_pin_counts s (S:diagonal_soup) x i =
    isum (tr_tensor_diagonal_soup_config s S x)
      (\m. if tr_tensor_diagonal_soup_exponent S m = --(&i) then tr_tensor_diagonal_soup_weights S m else &0)`;;

let tr_tensor_diagonal_soup_group = new_definition
 `tr_tensor_diagonal_soup_group (S:diagonal_soup) m k =
    tr_tensor_diagonal_mfilter (\r. tr_tensor_diagonal_soup_key S r = k) m`;;

let tr_tensor_diagonal_soup_sparsity = new_definition
 `tr_tensor_diagonal_soup_sparsity (S:diagonal_soup) m =
    nsum (tr_tensor_diagonal_soup_Key S)
      (\k. (if tr_tensor_diagonal_soup_group S m k = tr_tensor_diagonal_mempty then 0 else 1) +
           CARD {c | c IN tr_tensor_diagonal_soup_Coord S /\
                     ~(tr_tensor_diagonal_soup_charges S (tr_tensor_diagonal_soup_group S m k) c = &0)})`;;

let tr_tensor_diagonal_soup_small_a = new_definition
 `tr_tensor_diagonal_soup_small_a s (S:diagonal_soup) <=>
    tr_tensor_diagonal_soup_cap S <= tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak + 10 EXP 20) /\
    (!x m. tr_tensor_diagonal_soup_valid s S x m
           ==> tr_tensor_diagonal_soup_sparsity S m <= tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap)) /\
    (!x m k. tr_tensor_diagonal_soup_valid s S x m /\ k IN tr_tensor_diagonal_soup_Key S
             ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_soup_group S m k) <= tr_tensor_diagonal_scale_B s (10 EXP 950))`;;

let tr_tensor_diagonal_soup_small_b = new_definition
 `tr_tensor_diagonal_soup_small_b s (S:diagonal_soup) <=>
    tr_tensor_diagonal_soup_cap S <= tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 10)`;;

let tr_tensor_diagonal_scale_pin = new_definition
 `tr_tensor_diagonal_scale_pin s = {i:num | i < tr_tensor_diagonal_scale_D s + 1}`;;

let TR_TENSOR_DIAGONAL_SOUP_VAL_BY_PIN = prove
 (`!s (S:diagonal_soup) x.
     tr_tensor_diagonal_soup S
     ==> tr_tensor_diagonal_soup_val s S x =
         sum (tr_tensor_diagonal_scale_pin s)
             (\i. &2 zpow (--(&i)) * real_of_int (tr_tensor_diagonal_soup_pin_counts s S x i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`s:tr_tensor_diagonal_scale`; `x:(num->bool)->bool`] o
    MATCH_MP TR_TENSOR_DIAGONAL_SOUP_CONFIG_FINITE) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_soup_pin_counts; int_isum;
    GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:R->num` THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_config; IN_ELIM_THM; tr_tensor_diagonal_soup_valid] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?k. tr_tensor_diagonal_soup_exponent (S:diagonal_soup) m = --(&k) /\
                    k <= tr_tensor_diagonal_scale_D s` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(--(tr_tensor_diagonal_soup_exponent (S:diagonal_soup) m))` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ; tr_tensor_diagonal_soup_term; COND_RAND;
    int_of_num_th; REAL_MUL_RZERO] THEN
  TRANS_TAC EQ_TRANS
   `sum {i | i < tr_tensor_diagonal_scale_D s + 1}
      (\i. if i = k then &2 zpow -- &k *
                          real_of_int (tr_tensor_diagonal_soup_weights (S:diagonal_soup) m)
           else &0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_DELTA; IN_ELIM_THM; ARITH_RULE `k <= d ==> k < d + 1`];
    ASM_SMT_TAC[SUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Hypercube wirings and the Host format.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_scale_cables = new_definition
 `tr_tensor_diagonal_scale_cables s =
    cartesian_product {i:num | i < tr_tensor_diagonal_scale_L s}
      (\i. {u:num->bool | EXTENSIONAL {j:num | j < tr_tensor_diagonal_scale_n s} u})`;;

let tr_tensor_diagonal_scale_neighbor = new_definition
 `tr_tensor_diagonal_scale_neighbor (s:tr_tensor_diagonal_scale) (p:num->bool) i =
    \j. if j = i then ~(p j) else p j`;;

let TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_NEIGHBOR = prove
 (`!s p i. tr_tensor_diagonal_scale_neighbor s (tr_tensor_diagonal_scale_neighbor s p i) i = p`,
  ASM_SMT_TAC[tr_tensor_diagonal_scale_neighbor; FUN_EQ_THM]);;

let TR_TENSOR_DIAGONAL_SCALE_NEIGHBOR_PID = prove
 (`!s p i. p IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s
           ==> tr_tensor_diagonal_scale_neighbor s p i IN tr_tensor_diagonal_scale_pid s`,
  REWRITE_TAC[tr_tensor_diagonal_scale_pid; tr_tensor_diagonal_scale_neighbor; IN_ELIM_THM;
              TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL] THEN
  MESON_TAC[]);;

let tr_tensor_diagonal_scale_paired = new_definition
 `tr_tensor_diagonal_scale_paired s (c:(num->bool)->num->num->bool) <=>
    !p i j. p IN tr_tensor_diagonal_scale_pid s /\ i < tr_tensor_diagonal_scale_L s /\ j < tr_tensor_diagonal_scale_n s
            ==> c p i j = c (tr_tensor_diagonal_scale_neighbor s p i) i (tr_tensor_diagonal_scale_n s - 1 - j)`;;

let tr_tensor_diagonal_scale_wiring = new_definition
 `tr_tensor_diagonal_scale_wiring s =
    {c | c IN cartesian_product (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_scale_cables s) /\
         tr_tensor_diagonal_scale_paired s c}`;;

let tr_tensor_diagonal_host_pin_counts = new_definition
 `tr_tensor_diagonal_host_pin_counts s (Fh:(num->bool)->bool->num->(num->num->bool)->int)
                     (x:(num->bool)->bool) i =
    isum (tr_tensor_diagonal_scale_wiring s)
      (\c. iproduct (tr_tensor_diagonal_scale_pid s) (\p. Fh p (x p) i (c p)))`;;

let tr_tensor_diagonal_host_val = new_definition
 `tr_tensor_diagonal_host_val s (Fh:(num->bool)->bool->num->(num->num->bool)->int) x =
    sum (tr_tensor_diagonal_scale_pin s)
      (\i. &2 zpow (--(&i)) * real_of_int (tr_tensor_diagonal_host_pin_counts s Fh x i))`;;

let TR_TENSOR_DIAGONAL_HOST_VAL_EQ_ONE_ADD = prove
 (`!s Fh (S:diagonal_soup) x.
     tr_tensor_diagonal_soup S /\
     (!i. i IN tr_tensor_diagonal_scale_pin s
          ==> tr_tensor_diagonal_host_pin_counts s Fh x i =
              (if i = 0 then &1 else &0) + tr_tensor_diagonal_soup_pin_counts s S x i)
     ==> tr_tensor_diagonal_host_val s Fh x = &1 + tr_tensor_diagonal_soup_val s S x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_SOUP_VAL_BY_PIN; tr_tensor_diagonal_host_val] THEN
  TRANS_TAC EQ_TRANS
   `sum (tr_tensor_diagonal_scale_pin s)
      (\i. (if i = 0 then &1 else (&0:real)) +
           &2 zpow (--(&i:int)) *
           real_of_int (tr_tensor_diagonal_soup_pin_counts s (S:diagonal_soup) x i))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; REAL_ZPOW_0];
    SIMP_TAC[SUM_ADD; tr_tensor_diagonal_scale_pin; FINITE_NUMSEG_LT; SUM_DELTA; IN_ELIM_THM;
      ARITH_RULE `0 < d + 1`]]);;
