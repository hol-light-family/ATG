(* ========================================================================= *)
(* Matrices of creation and contraction on the ordered exterior basis, their *)
(* anticommutation identity, and the choice of an exterior degree whose two  *)
(* adjacent log dimensions have a given supporting slope.                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - An index is a number i < Q, and a set of indices is a set S:num->bool  *)
(*    of numbers below Q. A level is a set                                   *)
(*      rh_price_joint_level Q b  (the S with S SUBSET the i below Q and     *)
(*                                 CARD S = b)                               *)
(*    and the dimensions are the CARD (rh_price_joint_level Q b).            *)
(*  - The ring is k:A ring. A matrix indexed by two levels is a function of  *)
(*    two sets (only the entries on the levels matter):                      *)
(*    rh_price_joint_create k i U S and rh_price_joint_contract k j R S do   *)
(*    not depend on b. Matrix products are written out as ring_sum over the  *)
(*    middle level, and the identity matrix as                               *)
(*    if R = S then ring_1 k else ring_0 k.                                  *)
(*  - RH_PRICE_JOINT_ANTICOMMUTATOR needs i < Q and j < Q.                   *)
(*  - RH_PRICE_JOINT_CARD_LEVEL states the cardinality of a level and that   *)
(*    the level is FINITE.                                                   *)
(*  - The sign lemmas and the entry lemmas are internal (not used outside    *)
(*    this file): RH_PRICE_JOINT_SIGN_SQ, _SIGN_DELETE_SELF,                 *)
(*    _SIGN_INSERT_SELF, _SIGN_INSERT, _SIGN_CANCEL, _CONTRACT_CREATE and    *)
(*    _CREATE_CONTRACT.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_joint_sign = new_definition
 `rh_price_joint_sign (k:A ring) (i:num) (S:num->bool) =
        ring_pow k (ring_neg k (ring_1 k)) (CARD {j | j IN S /\ j < i})`;;

let rh_price_joint_level = new_definition
 `rh_price_joint_level (Q:num) (b:num) =
        {S:num->bool | S SUBSET {i | i < Q} /\ CARD S = b}`;;

let RH_PRICE_JOINT_SIGN = prove
 (`!(k:A ring) i S. rh_price_joint_sign k i S IN ring_carrier k`,
  SIMP_TAC[rh_price_joint_sign; RING_POW; RING_NEG; RING_1]);;

let RH_PRICE_JOINT_SIGN_SQ = prove
 (`!(k:A ring) i S.
        ring_mul k (rh_price_joint_sign k i S) (rh_price_joint_sign k i S) =
        ring_1 k`,
  ASM_SMT_TAC[rh_price_joint_sign; RING_MUL_POW; RING_NEG; RING_1; RING_MUL_LNEG;
    RING_NEG_NEG; RING_MUL_LID; RING_POW_ONE]);;

let RH_PRICE_JOINT_SIGN_DELETE_SELF = prove
 (`!(k:A ring) i S.
        rh_price_joint_sign k i (S DELETE i) = rh_price_joint_sign k i S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_joint_sign; IN_DELETE] THEN
  ASM_SMT_TAC[EXTENSION]);;

let RH_PRICE_JOINT_SIGN_INSERT_SELF = prove
 (`!(k:A ring) i S.
        rh_price_joint_sign k i (i INSERT S) = rh_price_joint_sign k i S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_joint_sign; IN_INSERT] THEN
  ASM_SMT_TAC[EXTENSION]);;

let RH_PRICE_JOINT_SIGN_INSERT = prove
 (`!(k:A ring) i j S.
        FINITE S /\ ~(i IN S)
        ==> rh_price_joint_sign k j (i INSERT S) =
            if i < j then ring_neg k (rh_price_joint_sign k j S)
            else rh_price_joint_sign k j S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_price_joint_sign] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `{x:num | x IN i INSERT S /\ x < j} =
                  i INSERT {x | x IN S /\ x < j}` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_RESTRICT] THEN
    ASM_SMT_TAC[ring_pow; RING_MUL_LNEG; RING_MUL_LID; RING_POW; RING_NEG;
                RING_1];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

let RH_PRICE_JOINT_SIGN_CANCEL = prove
 (`!(k:A ring) i j S.
        FINITE S /\ ~(i = j) /\ ~(i IN S) /\ j IN S
        ==> ring_add k
              (ring_mul k (rh_price_joint_sign k i S)
                          (rh_price_joint_sign k j (i INSERT S)))
              (ring_mul k (rh_price_joint_sign k j S)
                          (rh_price_joint_sign k i (S DELETE j))) =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_price_joint_sign (k:A ring) i S =
                rh_price_joint_sign k i (j INSERT (S DELETE j))`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRICE_JOINT_SIGN_INSERT; FINITE_DELETE; IN_DELETE] THEN
  MP_TAC(ISPECL [`k:A ring`; `j:num`; `S:num->bool`] RH_PRICE_JOINT_SIGN) THEN
  MP_TAC(ISPECL [`k:A ring`; `i:num`; `S DELETE (j:num)`] RH_PRICE_JOINT_SIGN) THEN
  ASM_CASES_TAC `i:num < j` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(j:num < i)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; RING_TAC];
    SUBGOAL_THEN `j:num < i` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; RING_TAC]]);;

let RH_PRICE_JOINT_CARD_LEVEL = prove
 (`!Q b. FINITE(rh_price_joint_level Q b) /\
         CARD(rh_price_joint_level Q b) = binom(Q,b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `rh_price_joint_level Q b =
                {t | t SUBSET {i:num | i < Q} /\ t HAS_SIZE b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_price_joint_level; EXTENSION; IN_ELIM_THM; HAS_SIZE] THEN
    MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT];
    ASM_SMT_TAC[HAS_SIZE; HAS_SIZE_RESTRICTED_POWERSET; FINITE_NUMSEG_LT;
      CARD_NUMSEG_LT]]);;

let rh_price_joint_create = new_definition
 `rh_price_joint_create (k:A ring) (i:num) (U:num->bool) (S:num->bool) =
        if ~(i IN S) /\ U = i INSERT S then rh_price_joint_sign k i S
        else ring_0 k`;;

let rh_price_joint_contract = new_definition
 `rh_price_joint_contract (k:A ring) (j:num) (R:num->bool) (S:num->bool) =
        if j IN S /\ R = S DELETE j then rh_price_joint_sign k j S
        else ring_0 k`;;

let RH_PRICE_JOINT_CREATE = prove
 (`!(k:A ring) i U S. rh_price_joint_create k i U S IN ring_carrier k`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_price_joint_create; RH_PRICE_JOINT_SIGN; RING_0]);;

let RH_PRICE_JOINT_CONTRACT = prove
 (`!(k:A ring) j R S. rh_price_joint_contract k j R S IN ring_carrier k`,
  ASM_SMT_TAC[rh_price_joint_contract; RH_PRICE_JOINT_SIGN; RING_0]);;

let RH_PRICE_JOINT_LEVEL = prove
 (`!Q b S. S IN rh_price_joint_level Q b <=>
           FINITE S /\ S SUBSET {i | i < Q} /\ CARD S = b`,
  REWRITE_TAC[rh_price_joint_level; IN_ELIM_THM] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT]);;

let RH_PRICE_JOINT_CONTRACT_CREATE = prove
 (`!(k:A ring) Q b i j R S.
        i < Q /\ S IN rh_price_joint_level Q (b + 1)
        ==> ring_sum k (rh_price_joint_level Q (b + 2))
              (\U. ring_mul k (rh_price_joint_contract k j R U)
                              (rh_price_joint_create k i U S)) =
            if ~(i IN S)
            then ring_mul k (rh_price_joint_contract k j R (i INSERT S))
                            (rh_price_joint_sign k i S)
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum k (rh_price_joint_level Q (b + 2)) (\U. if U = i INSERT S
    then if ~(i IN S) then ring_mul k (rh_price_joint_contract k j R (i INSERT S))
    (rh_price_joint_sign k i S) else ring_0 k else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; rh_price_joint_create; RING_MUL_RZERO;
                RH_PRICE_JOINT_CONTRACT];
    REWRITE_TAC[RING_SUM_DELTA]] THEN
  ASM_SMT_TAC[RING_MUL; RH_PRICE_JOINT_CONTRACT; RH_PRICE_JOINT_SIGN;
    RH_PRICE_JOINT_LEVEL; FINITE_INSERT; CARD_CLAUSES]);;

let RH_PRICE_JOINT_CREATE_CONTRACT = prove
 (`!(k:A ring) Q b i j R S.
        S IN rh_price_joint_level Q (b + 1)
        ==> ring_sum k (rh_price_joint_level Q b)
              (\V. ring_mul k (rh_price_joint_create k i R V)
                              (rh_price_joint_contract k j V S)) =
            if j IN S
            then ring_mul k (rh_price_joint_create k i R (S DELETE j))
                            (rh_price_joint_sign k j S)
            else ring_0 k`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum k (rh_price_joint_level Q b) (\V. if V = S DELETE j then
    if j IN S then ring_mul k (rh_price_joint_create k i R (S DELETE j))
    (rh_price_joint_sign k j S) else ring_0 k else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; rh_price_joint_contract; RING_MUL_RZERO;
                RH_PRICE_JOINT_CREATE];
    REWRITE_TAC[RING_SUM_DELTA]] THEN
  ASM_SMT_TAC[RING_MUL; RH_PRICE_JOINT_CREATE; RH_PRICE_JOINT_SIGN;
    RH_PRICE_JOINT_LEVEL; FINITE_DELETE; CARD_DELETE]);;

let RH_PRICE_JOINT_ANTICOMMUTATOR = prove
 (`!(k:A ring) Q b i j R S.
        i < Q /\ j < Q /\
        R IN rh_price_joint_level Q (b + 1) /\
        S IN rh_price_joint_level Q (b + 1)
        ==> ring_add k
             (ring_sum k (rh_price_joint_level Q (b + 2))
                (\U. ring_mul k (rh_price_joint_contract k j R U)
                                (rh_price_joint_create k i U S)))
             (ring_sum k (rh_price_joint_level Q b)
                (\V. ring_mul k (rh_price_joint_create k i R V)
                                (rh_price_joint_contract k j V S))) =
            if i = j /\ R = S then ring_1 k else ring_0 k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_PRICE_JOINT_CONTRACT_CREATE; RH_PRICE_JOINT_CREATE_CONTRACT] THEN
  SUBGOAL_THEN `FINITE(S:num->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_PRICE_JOINT_LEVEL]; ALL_TAC] THEN
  REWRITE_TAC[rh_price_joint_create; rh_price_joint_contract] THEN
  ASM_CASES_TAC `j:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[IN_INSERT; IN_DELETE] THEN
    ASM_CASES_TAC `(i:num) IN S` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[INSERT_DELETE; RH_PRICE_JOINT_SIGN_DELETE_SELF];
      ASM_SIMP_TAC[SET_RULE `~((x:num) IN s) ==> (x INSERT s) DELETE x = s`;
                   RH_PRICE_JOINT_SIGN_INSERT_SELF]] THEN
    ASM_SMT_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LZERO; RING_0; RING_MUL;
      RH_PRICE_JOINT_SIGN; RH_PRICE_JOINT_SIGN_SQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT; IN_DELETE] THEN
  ASM_CASES_TAC `(i:num) IN S` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RH_PRICE_JOINT_SIGN];
    ALL_TAC] THEN
  ASM_CASES_TAC `(j:num) IN S` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RH_PRICE_JOINT_SIGN]] THEN
  ASM_SIMP_TAC[DELETE_INSERT] THEN
  COND_CASES_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_JOINT_SIGN_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL t RH_PRICE_JOINT_SIGN))
   [[`k:A ring`; `i:num`; `S:num->bool`];
    [`k:A ring`; `j:num`; `(i:num) INSERT S`];
    [`k:A ring`; `j:num`; `S:num->bool`];
    [`k:A ring`; `i:num`; `S DELETE (j:num)`]] THEN
  RING_TAC);;

let RH_PRICE_JOINT_NONEMPTY_LEVEL = prove
 (`!Q b. b <= Q ==> ~(rh_price_joint_level Q b = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `{i:num | i < b}` THEN
  REWRITE_TAC[rh_price_joint_level; IN_ELIM_THM; CARD_NUMSEG_LT; SUBSET] THEN
  ASM_ARITH_TAC);;

let RH_PRICE_JOINT_EXISTS_LEVEL = prove
 (`!(Q:num) (d:real) (c:real).
        0 < Q /\ abs c < d * log(&Q)
        ==> ?b. b + 2 <= Q /\
                d * (log(&(CARD(rh_price_joint_level Q (b + 2)))) -
                     log(&(CARD(rh_price_joint_level Q (b + 1))))) <= c /\
                d * (log(&(CARD(rh_price_joint_level Q b))) -
                     log(&(CARD(rh_price_joint_level Q (b + 1))))) <= --c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_PRICE_JOINT_CARD_LEVEL] THEN
  ABBREV_TAC `pf = \j. d * log(&(binom(Q,j))) - c * &j` THEN
  MP_TAC(ISPEC `IMAGE (pf:num->real) {j | j <= Q}` SUP_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LE; IMAGE_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k:num = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BINOM_1; binom; LOG_1]; ALL_TAC] THEN
  EXISTS_TAC `k - 1:num` THEN ASM_SMT_TAC[BINOM_SYM; BINOM_1; LOG_1]);;
