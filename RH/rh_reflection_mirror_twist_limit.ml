(* ========================================================================= *)
(* Fekete's lemma and the passage to the limit finish the twist theorem of   *)
(* the ERH paper. The twist price                                            *)
(* rh_reflection_mirror_twist_twist_price k p S x of a two-page object x is  *)
(* the limit of the net cost per lane of its full twists (it bounds every    *)
(* normalized cost; RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT), it        *)
(* satisfies the core twist laws                                             *)
(* (RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LAWS), every list twist cost is   *)
(* at most the lane count times the twist price                              *)
(* (RH_REFLECTION_MIRROR_TWIST_COST_LE), and on labels over the doubled      *)
(* sites the twist is the mirror tensor                                      *)
(* (RH_REFLECTION_MIRROR_TWIST_TWIST_MIRROR), which gives the limit formula  *)
(* of the twist statement (RH_REFLECTION_MIRROR_TWIST_MIRROR_LIMIT).         *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_mirror_twist_cost.ml.                    *)
(* - rh_reflection_mirror_twist_twist_price k p S x is the sup of the costs  *)
(*   per lane (the cost of x for the full list on n lanes, divided by n)     *)
(*   for n >= 1 when they are bounded above, and 0 otherwise. The n lanes    *)
(*   are the numbers below n, with the tags rh_reflection_mirror_twist_perms *)
(*   and the decoding rh_reflection_mirror_twist_full.                       *)
(* - The limits are ---> l sequentially; the bits of the permutations of     *)
(*   the n lanes in RH_REFLECTION_MIRROR_TWIST_MIRROR_LIMIT are              *)
(*   tr_tensor_bits of the codes rh_reflection_mirror_perms n of             *)
(*   RH/rh_reflection_mirror_spec.ml (as in the twist statement, see         *)
(*   RH/rh_reflection_mirror_twist_spec.ml; FACT n elements). The index      *)
(*   set of RH_REFLECTION_MIRROR_TWIST_MIRROR_LIMIT is a finite set          *)
(*   As:B->bool of any type; with one more index it is the set               *)
(*   NONE INSERT IMAGE SOME As; the raw label is                             *)
(*   tr_schanuel_tensor_price_raw_label, the doubled sites and the mirror    *)
(*   tensor are rh_reflection_mirror_twist_double and                        *)
(*   rh_reflection_mirror_twist_mirror_raw of                                *)
(*   RH/rh_reflection_mirror_twist_spec.ml.                                  *)
(* - RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT and                        *)
(*   RH_REFLECTION_MIRROR_TWIST_TWIST_MIRROR are used only in this file.     *)
(*   Internal lemmas: RH_REFLECTION_MIRROR_TWIST_LIMIT_SUPERADD, _FEKETE     *)
(*   (Fekete's lemma for nonnegative superadditive sequences), _ENUM, _SEQ,  *)
(*   _LE, _FACTOR, _TRANSPOSE, _PERMS_BITS.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The twist price.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_twist_price = new_definition
 `rh_reflection_mirror_twist_twist_price (k:A ring)
      (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
      (x:(real^2+real^2)layout#(idx->A)) =
    if ?b. !n. 1 <= n
               ==> rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                     (rh_reflection_mirror_twist_perms {i:num | i < n})
                     (rh_reflection_mirror_twist_full {i:num | i < n}) x /
                   &n <= b
    then sup {rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                (rh_reflection_mirror_twist_perms {i:num | i < n})
                (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n |
              n | 1 <= n}
    else &0`;;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_SUPERADD = prove
 (`!(a:num->real) m.
     (!n. &0 <= a n) /\ (!m n. a m + a n <= a (m + n))
     ==> !q r. &q * a m + a r <= a (q * m + r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; MULT_CLAUSES; ADD_CLAUSES; REAL_LE_REFL];
    ASM_SMT_TAC[]]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_FEKETE = prove
 (`!(a:num->real) C.
     (!n. &0 <= a n) /\ (!m n. a m + a n <= a (m + n)) /\ (!n. a n <= &n * C)
     ==> ((\n. a n / &n) ---> sup {a n / &n | n | 1 <= n}) sequentially /\
         (!n. 0 < n ==> a n / &n <= sup {a n / &n | n | 1 <= n})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = {(a:num->real) n / &n | n | 1 <= n}` THEN
  SUBGOAL_THEN `~(s:real->bool = {}) /\ (?b. !x. x IN s ==> x <= b)` (LABEL_TAC "sb") THENL
   [EXPAND_TAC "s" THEN ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  USE_THEN "sb" (MP_TAC o MATCH_MP SUP) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. 0 < n ==> (a:num->real) n / &n <= sup s` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "s" THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TENDSTO_REAL_EPS_DELTA; EVENTUALLY_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real->bool`; `sup s - e / &2`] SUP_APPROACH) THEN
  ANTS_TAC THENL [USE_THEN "sb" (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC;
                  ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:real` MP_TAC) THEN
  SUBGOAL_THEN `(z:real) IN s <=> ?m. 1 <= m /\ z = (a:num->real) m / &m`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC `L = sup s - e / &2` THEN
  MP_TAC(SPEC `e / &2` REAL_ARCH) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `&m * abs L`) THEN
  EXISTS_TAC `N + m + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n /\ &0 < &m` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->real) n / &n <= sup s` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sup s - e < (a:num->real) n / &n` MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  ASM_CASES_TAC `L <= &0` THENL
   [TRANS_TAC REAL_LTE_TRANS `&0` THEN ASM_REWRITE_TAC[REAL_ARITH `a * n < &0 <=> &0 < --a * n`]
      THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m * L < (a:num->real) m` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `m:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = n DIV m` THEN ABBREV_TAC `r = n MOD m` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_LIMIT_SUPERADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`q:num`; `r:num`]) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `n:num`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&q * (&m * L) <= &q * (a:num->real) m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&n - &m) * L <= (&q * &m) * L` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&N * e / &2 <= &n * e / &2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs L = L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> ((\n. rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                    (rh_reflection_mirror_twist_perms {i:num | i < n})
                    (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n)
             ---> rh_reflection_mirror_twist_twist_price k p S x)
            sequentially /\
            (!n. 0 < n
                 ==> rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                       (rh_reflection_mirror_twist_perms {i:num | i < n})
                       (rh_reflection_mirror_twist_full {i:num | i < n}) x /
                     &n <= rh_reflection_mirror_twist_twist_price k p S x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `a = \n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                    (rh_reflection_mirror_twist_perms {i:num | i < n})
                    (rh_reflection_mirror_twist_full {i:num | i < n})
                    (x:(real^2+real^2)layout#(idx->A))` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
                 `x:(real^2+real^2)layout#(idx->A)`]
    (INST_TYPE [`:num`,`:N`] RH_REFLECTION_MIRROR_TWIST_COST_BOUND)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  SUBGOAL_THEN
   `(!n. &0 <= (a:num->real) n) /\ (!m n. a m + a n <= a (m + n)) /\
    (!n. a n <= &n * C)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_COST_NONNEG THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RH_REFLECTION_MIRROR_TWIST_COST_PERMS];
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_ADD];
      ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_LIMIT_FEKETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_twist_twist_price (k:A ring) p S x =
    sup {(a:num->real) n / &n | n | 1 <= n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_twist_twist_price] THEN
    SUBGOAL_THEN
     `?b. !n. 1 <= n
              ==> rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                    (rh_reflection_mirror_twist_perms {i:num | i < n})
                    (rh_reflection_mirror_twist_full {i:num | i < n})
                    (x:(real^2+real^2)layout#(idx->A)) / &n <= b`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `C:real` THEN ASM_SMT_TAC[REAL_LE_LDIV_EQ];
      EXPAND_TAC "a" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "a" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Costs of lists, the core laws, the limit formula.                         *)
(* ------------------------------------------------------------------------- *)

let RH_REFLECTION_MIRROR_TWIST_LIMIT_ENUM = prove
 (`!Ns:N->bool. FINITE Ns ==> ?e. BIJ e Ns {i:num | i < CARD Ns}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Ns:N->bool`; `{i:num | i < CARD(Ns:N->bool)}`] CARD_EQ_BIJECTION) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let RH_REFLECTION_MIRROR_TWIST_COST_LE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (Ns:N->bool) (Is:idx->bool) (pm:idx->N->N)
    (x:(real^2+real^2)layout#(idx->A)).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE Ns /\ ~(Ns = {}) /\
        FINITE Is /\ ~(Is = {}) /\
        (!i. i IN Is ==> pm i permutes Ns) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S)
        ==> rh_reflection_mirror_twist_cost k p S Ns Is pm x <=
            &(CARD Ns) * rh_reflection_mirror_twist_twist_price k p S x`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_LIST_LE;
    RH_REFLECTION_MIRROR_TWIST_LIMIT_ENUM; RH_REFLECTION_MIRROR_TWIST_COST_CONGR;
    RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT; CARD_EQ_0; REAL_LE_LDIV_EQ]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_SEQ = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) (f:num->real) l.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        (f ---> l) sequentially /\
        (!n. 0 < n
             ==> rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                   (rh_reflection_mirror_twist_perms {i:num | i < n})
                   (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n = f n)
        ==> rh_reflection_mirror_twist_twist_price k p S x = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `f:num->real` THEN ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                   (rh_reflection_mirror_twist_perms {i:num | i < n})
                   (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n` THEN
  ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `1` THEN ASM_SMT_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_LE = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) (f:num->real) l.
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        (f ---> l) sequentially /\
        (!n. 0 < n
             ==> rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                   (rh_reflection_mirror_twist_perms {i:num | i < n})
                   (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n <= f n)
        ==> rh_reflection_mirror_twist_twist_price k p S x <= l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
           (rh_reflection_mirror_twist_perms {i:num | i < n})
           (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n`;
    `f:num->real`] THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `1` THEN ASM_SMT_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_FACTOR = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (x:(real^2+real^2)layout#(idx->A)) (y:(real^2)layout#(idx->A))
    (f:real^2->real^2+real^2).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\
        x IN rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
        y IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k) /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        (f = rh_reflection_mirror_page1 \/ f = rh_reflection_mirror_page2 S)
        ==> rh_reflection_mirror_twist_twist_price k p S
              (tr_schanuel_tensor_price_obj_mul k x
                 (tr_schanuel_tensor_price_obj_map k f y)) =
            rh_reflection_mirror_twist_twist_price k p S x + p y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_SEQ THEN
  EXISTS_TAC `\n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                   (rh_reflection_mirror_twist_perms {i:num | i < n})
                   (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n +
                 (p:(real^2)layout#(idx->A)->real) y` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC_ALL RH_TENSOR_RATE_OBJS_CLAUSES)))) THEN
    ASM_SIMP_TAC[rh_tensor_rate_objs; IN_ELIM_THM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RH_REFLECTION_MIRROR_PAGES];
    ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_COST_FACTOR; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
      RH_REFLECTION_MIRROR_TWIST_COST_PERMS] THEN
    SUBGOAL_THEN `&0 < &n` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; CONV_TAC REAL_FIELD]]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LAWS = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {})
        ==> rh_reflection_mirror_twist_core_laws k p S
              (rh_reflection_mirror_twist_twist_price k p S)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `rh_reflection_mirror_pages S`] RH_TENSOR_RATE_OBJS_CLAUSES) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN rh_tensor_rate_objs (k:A ring) (rh_reflection_mirror_pages S)
        ==> ((\n. rh_reflection_mirror_twist_cost k p S {i:num | i < n}
                    (rh_reflection_mirror_twist_perms {i:num | i < n})
                    (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n)
             ---> rh_reflection_mirror_twist_twist_price k p S x) sequentially`
  (LABEL_TAC "lim") THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_core_laws] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_SEQ THEN
    ASM_SMT_TAC[REALLIM_CONST; RH_REFLECTION_MIRROR_TWIST_COST_ZERO];
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_SEQ THEN
    EXISTS_TAC `\n:num. &0` THEN ASM_REWRITE_TAC[REALLIM_CONST] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_COST_PERMS; FINITE_NUMSEG_LT;
      RH_REFLECTION_MIRROR_TWIST_COST_ONE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_LE THEN
    EXISTS_TAC `\n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                     (rh_reflection_mirror_twist_perms {i:num | i < n})
                     (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n` THEN
    ASM_SIMP_TAC[real_div; REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_POS;
      RH_REFLECTION_MIRROR_TWIST_COST_RES; FINITE_NUMSEG_LT; RH_REFLECTION_MIRROR_TWIST_COST_PERMS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_LE THEN
    EXISTS_TAC `\n. rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                     (rh_reflection_mirror_twist_perms {i:num | i < n})
                     (rh_reflection_mirror_twist_full {i:num | i < n}) x / &n +
                   rh_reflection_mirror_twist_cost (k:A ring) p S {i:num | i < n}
                     (rh_reflection_mirror_twist_perms {i:num | i < n})
                     (rh_reflection_mirror_twist_full {i:num | i < n}) y / &n` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[real_div; GSYM REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_POS;
      RH_REFLECTION_MIRROR_TWIST_COST_PAIR; FINITE_NUMSEG_LT;
      RH_REFLECTION_MIRROR_TWIST_COST_PERMS];
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_LIMIT_FACTOR];
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_LIMIT_FACTOR]]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_TRANSPOSE = prove
 (`!(J:B->bool) (N:C->bool) X.
        FINITE J /\ FINITE N
        ==> BIJ (\x. ixfun J (\i. ixfun N (\m. ixapp J (ixapp N x m) i)))
                (ixpi N (\m. ixpi J (\i. X))) (ixpi J (\i. ixpi N (\m. X)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\y. ixfun (N:C->bool) (\m. ixfun (J:B->bool) (\i. ixapp N (ixapp J y i) m))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
    ALL_TAC; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_IXPI_TRANSPOSE THEN
  EXISTS_TAC `X:idx->bool` THEN ASM_REWRITE_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TWIST_MIRROR = prove
 (`!(k:A ring) (S:real^2->bool) (As:B->bool) (a:B->real^2) (b:real^2)
    (D:idx->bool) (n:num).
        field k /\ FINITE S /\ ~(S = {}) /\ FINITE As /\ ~(b IN S) /\
        FINITE D
        ==> rh_reflection_mirror_twist_twist k S {i:num | i < n}
              (rh_reflection_mirror_twist_perms {i:num | i < n})
              (rh_reflection_mirror_twist_full {i:num | i < n})
              (tr_schanuel_tensor_price_raw_label k (NONE INSERT IMAGE SOME As)
                 (rh_reflection_mirror_twist_double a b S) D) =
            tr_schanuel_tensor_price_raw_obj k
              (rh_reflection_mirror_twist_mirror_raw k As a b S D n)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = NONE INSERT IMAGE SOME (As:B->bool)` THEN
  SUBGOAL_THEN `FINITE (J:(B)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_mirror_raw] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_EQ_STAMP
     (rand w))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_PERMS; RING_0; RING_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `Nn = {i:num | i < n}` THEN
  SUBGOAL_THEN `FINITE (Nn:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Nn" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `BIJ (\c. rh_reflection_mirror_word_code n (rh_reflection_mirror_twist_full Nn c))
        (rh_reflection_mirror_twist_perms Nn) (rh_reflection_mirror_perms n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
    EXISTS_TAC `\w. rh_reflection_mirror_twist_perm_code (Nn:num->bool)
                      (rh_reflection_mirror_perm_of n w)` THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_PERMS; RH_REFLECTION_MIRROR_PERMS;
      RH_REFLECTION_MIRROR_TWIST_FORM_CODE_IN; RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `S:real^2->bool`; `\s:real^2. s`;
     `rh_reflection_mirror_twist_perms (Nn:num->bool)`; `rh_reflection_mirror_perms n`;
     `tr_tensor_layout_shared (J:(B)option->bool) (rh_reflection_mirror_twist_opt_elim (b:real^2) (a:B->real^2))
        (ixpow D n)`;
     `\c x. if !i j. i IN (As:B->bool) /\ j < n
                     ==> ixapp (Nn:num->bool) (ixapp (J:(B)option->bool) x NONE)
                           (rh_reflection_mirror_perm_of n c j) =
                         ixapp Nn (ixapp J x (SOME i)) j
            then ring_1 (k:A ring) else ring_0 k`;
     `\c. rh_reflection_mirror_word_code n (rh_reflection_mirror_twist_full (Nn:num->bool) c)`]
    RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_PERMS; RH_REFLECTION_MIRROR_PERMS; RING_0; RING_1];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt
      (rh_reflection_mirror_twist_placed
        (tr_schanuel_tensor_price_raw_label (k:A ring) (J:(B)option->bool)
           (rh_reflection_mirror_twist_double a b S) D) (Nn:num->bool)) =
    ixpi Nn (\m. ixpi J (\i. D)) /\
    tr_tensor_layout_fmt
      (tr_tensor_layout_shared J (rh_reflection_mirror_twist_opt_elim (b:real^2) (a:B->real^2))
         (ixpow D n)) =
    ixpi J (\i. ixpi Nn (\m. D))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_twist_placed; tr_schanuel_tensor_price_raw_label;
                TR_TENSOR_LAYOUT_REL_MAP] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; TR_TENSOR_LAYOUT_REL_SHARED;
                 TR_BASIC_FINITE_IXPOW] THEN
    EXPAND_TAC "Nn" THEN REWRITE_TAC[ixpow];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_twist] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC `\x. ixfun (J:(B)option->bool)
                    (\i. ixfun (Nn:num->bool) (\m. ixapp J (ixapp Nn x m) i))` THEN
  MP_TAC(ISPEC `Nn:num->bool` RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[rh_reflection_mirror_twist_packet; rh_reflection_mirror_twist_shuffle] THEN
    REWRITE_TAC[RING_PRODUCT];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_LIMIT_TRANSPOSE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
   `!i. i IN (J:(B)option->bool)
        ==> rh_reflection_mirror_fold_pages (rh_reflection_mirror_twist_double a b S i) =
            rh_reflection_mirror_twist_opt_elim (b:real^2) (a:B->real^2) i`
  ASSUME_TAC THENL
   [MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[rh_reflection_mirror_twist_double; rh_reflection_mirror_twist_opt_elim] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_PAGE2_OF_NOT_MEM; rh_reflection_mirror_page1;
                 rh_reflection_mirror_fold_pages];
    ALL_TAC] THEN
  SUBGOAL_THEN `ixpow D n = ixpi (Nn:num->bool) (\m. D)` ASSUME_TAC THENL
   [EXPAND_TAC "Nn" THEN REWRITE_TAC[ixpow]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_local; rh_reflection_mirror_twist_placed;
              tr_schanuel_tensor_price_raw_label; TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_BASIC_FINITE_IXPOW] THEN
  MAP_EVERY X_GEN_TAC [`s:real^2`; `x:idx`; `y:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:(B)option->bool`; `Nn:num->bool`; `D:idx->bool`]
    RH_REFLECTION_MIRROR_TWIST_LIMIT_TRANSPOSE) THEN
  ASM_SMT_TAC[BIJ; INJ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ];
    MAP_EVERY X_GEN_TAC [`c:idx`; `x:idx`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_reflection_mirror_twist_full (Nn:num->bool) c permutes Nn` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `sg = rh_reflection_mirror_twist_full (Nn:num->bool) c` THEN
  SUBGOAL_THEN `!j:num. j IN Nn <=> j < n` ASSUME_TAC THENL
   [EXPAND_TAC "Nn" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_reflection_mirror_perm_of n (rh_reflection_mirror_word_code n sg) = sg`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_SPEC_PERM_OF_CODE_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(B)option) IN J /\ (!i. i IN As ==> SOME i IN (J:(B)option->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN Nn ==> (sg:num->num) j IN Nn` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `!j:num. j IN Nn <=> j < n`)] THEN
  SIMP_TAC[TR_BASIC_IXAPP_IXFUN; ASSUME `FINITE (J:(B)option->bool)`;
           ASSUME `FINITE (Nn:num->bool)`; ASSUME `(NONE:(B)option) IN J`;
           ASSUME `!i. i IN As ==> SOME i IN (J:(B)option->bool)`;
           ASSUME `!j. j IN Nn ==> (sg:num->num) j IN Nn`] THEN
    SUBGOAL_THEN `!s. rh_reflection_mirror_twist_action (sg:num->num) s permutes Nn`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_SUM_THM; rh_reflection_mirror_twist_action] THEN
    ASM_REWRITE_TAC[PERMUTES_ID];
    ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_packet; rh_reflection_mirror_twist_shuffle;
              tr_schanuel_tensor_price_raw_label] THEN
  REWRITE_TAC[CONJUNCT1 TR_TENSOR_SHARED_APPLY] THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RING_PRODUCT_BOOLE; ASSUME `FINITE (Nn:num->bool)`] THEN
  SUBGOAL_THEN
   `x IN tr_tensor_layout_fmt
           (rh_reflection_mirror_twist_repeated
              (tr_tensor_layout_shared (J:(B)option->bool)
                 (rh_reflection_mirror_twist_double a b S) D) (Nn:num->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; TR_TENSOR_LAYOUT_REL_SHARED];
    ALL_TAC] THEN
  SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_SHARED; ASSUME `FINITE (J:(B)option->bool)`;
           ASSUME `FINITE (Nn:num->bool)`; ASSUME `FINITE (D:idx->bool)`;
           ASSUME `!s. rh_reflection_mirror_twist_action (sg:num->num) s permutes Nn`;
           ASSUME `x IN tr_tensor_layout_fmt
           (rh_reflection_mirror_twist_repeated
              (tr_tensor_layout_shared (J:(B)option->bool)
                 (rh_reflection_mirror_twist_double a b S) D) (Nn:num->bool))`] THEN
    MATCH_MP_TAC(MESON[] `(A <=> B) ==> ((if A then x else y:A) = (if B then x else y))`) THEN
  EXPAND_TAC "J" THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_double; rh_reflection_mirror_twist_opt_elim;
              rh_reflection_mirror_page1] THEN
  SIMP_TAC[RH_REFLECTION_MIRROR_PAGE2_OF_NOT_MEM; ASSUME `~((b:real^2) IN S)`;
           rh_reflection_mirror_twist_action] THEN
  SMT_TAC[]]);;

let RH_REFLECTION_MIRROR_TWIST_LIMIT_PERMS_BITS = prove
 (`!n. tr_tensor_bits (rh_reflection_mirror_twist_perms {i:num | i < n}) =
       tr_tensor_bits (rh_reflection_mirror_perms n)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `{i:num | i < n}` RH_REFLECTION_MIRROR_TWIST_COST_PERMS) THEN
  MP_TAC(ISPEC `{i:num | i < n}` RH_REFLECTION_MIRROR_TWIST_PERMS) THEN
  MP_TAC(SPEC `n:num` RH_REFLECTION_MIRROR_PERMS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN ASM_SMT_TAC[tr_tensor_bits]);;

let RH_REFLECTION_MIRROR_TWIST_MIRROR_LIMIT = prove
 (`!(k:A ring) (p:(real^2)layout#(idx->A)->real) (S:real^2->bool)
    (As:B->bool) (a:B->real^2) (b:real^2) (D:idx->bool).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE S /\ ~(S = {}) /\ FINITE As /\ ~(b IN S) /\
        FINITE D /\ ~(D = {})
        ==> ((\n. (p (tr_schanuel_tensor_price_raw_obj k
                       (rh_reflection_mirror_twist_mirror_raw k As a b S D n)) -
                   rh_reflection_mirror_wid k p S *
                   tr_tensor_bits (rh_reflection_mirror_perms n)) / &n)
             ---> rh_reflection_mirror_twist_twist_price k p S
                    (tr_schanuel_tensor_price_raw_obj k
                       (tr_schanuel_tensor_price_raw_label k
                          (NONE INSERT IMAGE SOME As)
                          (rh_reflection_mirror_twist_double a b S) D)))
            sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_BASIC_IS_PRICE_FIELD) THEN
  ABBREV_TAC `J = NONE INSERT IMAGE SOME (As:B->bool)` THEN
  SUBGOAL_THEN `FINITE (J:(B)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC `lab = tr_schanuel_tensor_price_raw_label (k:A ring)
       (J:(B)option->bool) (rh_reflection_mirror_twist_double a b S) D` THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw (k:A ring) lab /\
    tr_tensor_layout_supp (FST lab) SUBSET rh_reflection_mirror_pages S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lab" THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; tr_schanuel_tensor_price_raw_label] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (rh_reflection_mirror_twist_double (a:B->real^2) b S) J` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LABELS_SUPP_SHARED; SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[rh_reflection_mirror_twist_double; rh_reflection_mirror_twist_opt_elim] THEN
    SMT_TAC[RH_REFLECTION_MIRROR_PAGES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (k:A ring) lab IN
    rh_tensor_rate_objs k (rh_reflection_mirror_pages S) /\
    ~(tr_schanuel_tensor_price_raw_obj k lab = tr_schanuel_tensor_price_obj_zero k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lab" THEN REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_NE;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_LABEL_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(real^2)layout#(idx->A)->real`; `S:real^2->bool`;
     `tr_schanuel_tensor_price_raw_obj (k:A ring)
        (lab:(real^2+real^2)layout#(idx->A))`]
    RH_REFLECTION_MIRROR_TWIST_TWIST_PRICE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_REFLECTION_MIRROR_TWIST_COST_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RH_REFLECTION_MIRROR_TWIST_COST_PERMS] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TWIST_MIRROR;
    RH_REFLECTION_MIRROR_TWIST_LIMIT_PERMS_BITS]);;
