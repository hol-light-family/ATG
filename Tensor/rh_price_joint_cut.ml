(* ========================================================================= *)
(* The two-crossing decomposition with bounds on both slopes (a tensor       *)
(* identity of the ERH paper): T times an extra wire is the sum of two       *)
(* terms with integral cut diagrams, one with slope c and the other (with    *)
(* the legs of the extra wire swapped) with slope -c (RH_PRICE_JOINT_CUT).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Tensor formats are sets of idx: the index sets are formats             *)
(*    A, Y, R:idx->bool and pairs are ixpair, so the tensor T is TT:idx->K   *)
(*    on ixprod A Y and U is U:idx->K on ixprod (ixprod A Y) (ixprod R R).   *)
(*    Only the values on the formats matter; the equations are stated there. *)
(*  - The field is a ring k:K ring (field k where used) and an absolute      *)
(*    value is absolute_value k v (ANT/dedekind_absolute.ml).                *)
(*  - rh_price_joint_has_cut k v A Y R TT U d c quantifies over a finite     *)
(*    nonempty format B:idx->bool (a wire alphabet), with the maps           *)
(*    f, g:idx->idx->idx->K taking values in the carrier on the formats.     *)
(*    The sums over A and B are ring_sum over the formats.                   *)
(*  - rh_price_joint_flip_wire swaps the two legs of the last pair, with     *)
(*    RH_PRICE_JOINT_FLIP_WIRE_APPLY on codes.                               *)
(*  - RH_PRICE_JOINT_CUT: the alphabet R is a finite nonempty format; the    *)
(*    identity U + rh_price_joint_flip_wire V = tr_tensor_tmul k TT          *)
(*    (tr_tensor_wire k) holds on the format ixprod (ixprod A Y)             *)
(*    (ixprod R R), and U and V take values in the carrier there. The input  *)
(*    TT is assumed to take values in the carrier on ixprod A Y.             *)
(*  - RH_PRICE_JOINT_V_CREATE and RH_PRICE_JOINT_V_CONTRACT (on the matrices *)
(*    of Tensor/rh_price_joint_exterior.ml) hold for any absolute value.     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/dedekind_absolute.ml";;
needs "Tensor/tr_tensor_layout.ml";;
needs "Tensor/rh_price_joint_exterior.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_joint_has_cut = new_definition
 `rh_price_joint_has_cut (k:K ring) (v:K->real) (A:idx->bool) (Y:idx->bool)
                         (R:idx->bool) (TT:idx->K) (U:idx->K) (d:real)
                         (c:real) <=>
    ?(B:idx->bool) (f:idx->idx->idx->K) (g:idx->idx->idx->K).
        FINITE B /\ ~(B = {}) /\
        (!i s kk. i IN A /\ s IN R /\ kk IN B
                  ==> f i s kk IN ring_carrier k /\ v (f i s kk) <= &1) /\
        (!j t kk. j IN A /\ t IN R /\ kk IN B
                  ==> g j t kk IN ring_carrier k /\ v (g j t kk) <= &1) /\
        d * (log(&(CARD B)) - log(&(CARD R))) <= c /\
        (!i y s t.
            i IN A /\ y IN Y /\ s IN R /\ t IN R
            ==> U (ixpair (ixpair i y) (ixpair s t)) =
                ring_sum k A
                  (\j. ring_mul k (TT (ixpair j y))
                         (ring_sum k B
                            (\kk. ring_mul k (f i s kk) (g j t kk)))))`;;

let rh_price_joint_flip_wire = new_definition
 `rh_price_joint_flip_wire (U:idx->K) =
    \z. U (ixpair (ixfst z) (ixpair (ixsnd (ixsnd z)) (ixfst (ixsnd z))))`;;

let RH_PRICE_JOINT_FLIP_WIRE_APPLY = prove
 (`!(U:idx->K) x s t.
        rh_price_joint_flip_wire U (ixpair x (ixpair s t)) =
        U (ixpair x (ixpair t s))`,
  REWRITE_TAC[rh_price_joint_flip_wire; TR_BASIC_IXPAIR]);;

let RH_PRICE_JOINT_V_SIGN = prove
 (`!(k:K ring) v i S.
        absolute_value k v ==> v (rh_price_joint_sign k i S) <= &1`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_1 (k:K ring) = ring_0 k` THENL
   [ASM_SMT_TAC[RH_PRICE_JOINT_SIGN; RING_MUL_LID; RING_MUL_LZERO;
     ABSOLUTE_VALUE_0];
    ASM_SIMP_TAC[rh_price_joint_sign; ABSOLUTE_VALUE_POW; RING_NEG; RING_1;
      ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_1; REAL_POW_ONE; REAL_LE_REFL]]);;

let RH_PRICE_JOINT_V_CREATE = prove
 (`!(k:K ring) v i U S.
        absolute_value k v ==> v (rh_price_joint_create k i U S) <= &1`,
  ASM_SMT_TAC[rh_price_joint_create; RH_PRICE_JOINT_V_SIGN; ABSOLUTE_VALUE_0]);;

let RH_PRICE_JOINT_V_CONTRACT = prove
 (`!(k:K ring) v j R S.
        absolute_value k v ==> v (rh_price_joint_contract k j R S) <= &1`,
  ASM_SMT_TAC[rh_price_joint_contract; RH_PRICE_JOINT_V_SIGN; ABSOLUTE_VALUE_0]);;

let RH_PRICE_JOINT_ENUM = prove
 (`!A:idx->bool.
        FINITE A
        ==> ?n:idx->num. (!i. i IN A ==> n i < CARD A) /\
                         (!i j. i IN A /\ j IN A /\ n i = n j ==> i = j)`,
  ASM_SMT_TAC[HAS_SIZE_INDEX; HAS_SIZE]);;

let RH_PRICE_JOINT_LEVEL_CODE = prove
 (`!Q. ?enc:(num->bool)->idx dec.
        !S. S SUBSET {i | i < Q} ==> dec (enc S) = S`,
  GEN_TAC THEN
  EXISTS_TAC `\S:num->bool. ixfun {i:num | i < Q}
                              (\i. Ixn (if i IN S then 1 else 0))` THEN
  EXISTS_TAC `\x:idx. {i:num | i < Q /\ ixapp {i:num | i < Q} x i = Ixn 1}` THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT]);;

let RH_PRICE_JOINT_CUT_IDENTITY = prove
 (`!(k:K ring) (A:idx->bool) (TT:idx->K) (n:idx->num) Q b i y S1 S2.
        FINITE A /\ (!i. i IN A ==> n i < Q) /\
        (!i j. i IN A /\ j IN A /\ n i = n j ==> i = j) /\
        (!j. j IN A ==> TT (ixpair j y) IN ring_carrier k) /\ i IN A /\
        S1 IN rh_price_joint_level Q (b + 1) /\
        S2 IN rh_price_joint_level Q (b + 1)
        ==> ring_add k
             (ring_sum k A
               (\j. ring_mul k (TT (ixpair j y))
                     (ring_sum k (rh_price_joint_level Q (b + 2))
                       (\u. ring_mul k (rh_price_joint_contract k (n j) S2 u)
                                       (rh_price_joint_create k (n i) u S1)))))
             (ring_sum k A
               (\j. ring_mul k (TT (ixpair j y))
                     (ring_sum k (rh_price_joint_level Q b)
                       (\w. ring_mul k (rh_price_joint_create k (n i) S2 w)
                                       (rh_price_joint_contract k (n j) w S1))))) =
            ring_mul k (TT (ixpair i y))
                       (if S1 = S2 then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:K ring) A
      (\j. if j = i then (if (S2:num->bool) = S1 then TT (ixpair i y)
                          else ring_0 k)
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_ADD_LDISTRIB; RING_SUM;
      RH_PRICE_JOINT_ANTICOMMUTATOR] THEN
    ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let RH_PRICE_JOINT_CUT = prove
 (`!(k:K ring) v (A:idx->bool) (Y:idx->bool) (TT:idx->K) d c.
        field k /\ absolute_value k v /\ FINITE A /\ ~(A = {}) /\
        (!x. x IN ixprod A Y ==> TT x IN ring_carrier k) /\
        abs c < d * log(&(CARD A))
        ==> ?(R:idx->bool) (U:idx->K) (V:idx->K).
              FINITE R /\ ~(R = {}) /\
              (!z. z IN ixprod (ixprod A Y) (ixprod R R)
                   ==> U z IN ring_carrier k /\ V z IN ring_carrier k /\
                       ring_add k (U z) (rh_price_joint_flip_wire V z) =
                       tr_tensor_tmul k TT (tr_tensor_wire k) z) /\
              rh_price_joint_has_cut k v A Y R TT U d c /\
              rh_price_joint_has_cut k v A Y R TT V d (--c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 < CARD(A:idx->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_JOINT_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:idx->num`
   (CONJUNCTS_THEN2 ASSUME_TAC (fun ninj ->
  MP_TAC(SPECL [`CARD(A:idx->bool)`; `d:real`; `c:real`]
    RH_PRICE_JOINT_EXISTS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Q = CARD(A:idx->bool)` THEN
  MP_TAC(SPEC `Q:num` RH_PRICE_JOINT_LEVEL_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `enc:(num->bool)->idx` (X_CHOOSE_TAC
    `dec:idx->num->bool`)) THEN
  SUBGOAL_THEN `!m S. S IN rh_price_joint_level Q m
                      ==> (dec:idx->num->bool) (enc S) = S`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_JOINT_LEVEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. FINITE (IMAGE (enc:(num->bool)->idx) (rh_price_joint_level Q m)) /\
        CARD (IMAGE (enc:(num->bool)->idx) (rh_price_joint_level Q m)) =
        CARD (rh_price_joint_level Q m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; RH_PRICE_JOINT_CARD_LEVEL; CARD_IMAGE_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. m <= Q
                    ==> ~(IMAGE (enc:(num->bool)->idx)
                                (rh_price_joint_level Q m) = {})`
  ASSUME_TAC THENL
   [SIMP_TAC[IMAGE_EQ_EMPTY; RH_PRICE_JOINT_NONEMPTY_LEVEL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (enc:(num->bool)->idx) (rh_price_joint_level Q (b + 1))`;
    `\z. ring_sum (k:K ring) A
           (\j. ring_mul k (TT (ixpair j (ixsnd (ixfst z))))
                 (ring_sum k (rh_price_joint_level Q (b + 2))
                   (\u. ring_mul k
                         (rh_price_joint_contract k (n j)
                            ((dec:idx->num->bool) (ixsnd (ixsnd z))) u)
                         (rh_price_joint_create k (n (ixfst (ixfst z))) u
                            (dec (ixfst (ixsnd z)))))))`;
    `\z. ring_sum (k:K ring) A
           (\j. ring_mul k (TT (ixpair j (ixsnd (ixfst z))))
                 (ring_sum k (rh_price_joint_level Q b)
                   (\w. ring_mul k
                         (rh_price_joint_create k (n (ixfst (ixfst z)))
                            ((dec:idx->num->bool) (ixfst (ixsnd z))) w)
                         (rh_price_joint_contract k (n j) w
                            (dec (ixsnd (ixsnd z)))))))`] THEN
  ASM_SIMP_TAC[ARITH_RULE `b + 2 <= Q ==> b + 1 <= Q`] THEN
  REPEAT CONJ_TAC THENL
   [(* identity *)
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `S1:num->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `S2:num->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_FLIP_WIRE_APPLY; TR_BASIC_IXPAIR; RING_SUM;
      tr_tensor_tmul; tr_tensor_wire] THEN
    SUBGOAL_THEN `(enc:(num->bool)->idx) S1 = enc S2 <=> S1 = S2` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RH_PRICE_JOINT_CUT_IDENTITY THEN
    ASM_REWRITE_TAC[ninj] THEN ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD];
    (* the cut of U *)
    REWRITE_TAC[rh_price_joint_has_cut] THEN
    MAP_EVERY EXISTS_TAC
     [`IMAGE (enc:(num->bool)->idx) (rh_price_joint_level Q (b + 2))`;
      `\i s kk. rh_price_joint_create (k:K ring) ((n:idx->num) i)
                  ((dec:idx->num->bool) kk) (dec s)`;
      `\j t kk. rh_price_joint_contract (k:K ring) ((n:idx->num) j)
                  ((dec:idx->num->bool) t) (dec kk)`] THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_CREATE; RH_PRICE_JOINT_CONTRACT;
                 RH_PRICE_JOINT_V_CREATE; RH_PRICE_JOINT_V_CONTRACT] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                TR_BASIC_IXPAIR] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `S1:num->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `S2:num->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_SUM_IMAGE; RING_SUM_EQ; o_THM; RING_MUL_SYM;
      RH_PRICE_JOINT_CREATE; RH_PRICE_JOINT_CONTRACT];
    (* the cut of V *)
    REWRITE_TAC[rh_price_joint_has_cut] THEN
    MAP_EVERY EXISTS_TAC
     [`IMAGE (enc:(num->bool)->idx) (rh_price_joint_level Q b)`;
      `\i s kk. rh_price_joint_create (k:K ring) ((n:idx->num) i)
                  ((dec:idx->num->bool) s) (dec kk)`;
      `\j t kk. rh_price_joint_contract (k:K ring) ((n:idx->num) j)
                  ((dec:idx->num->bool) kk) (dec t)`] THEN
    ASM_SIMP_TAC[RH_PRICE_JOINT_CREATE; RH_PRICE_JOINT_CONTRACT;
                 RH_PRICE_JOINT_V_CREATE; RH_PRICE_JOINT_V_CONTRACT;
                 ARITH_RULE `b + 2 <= Q ==> b <= Q`] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                TR_BASIC_IXPAIR] THEN
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    X_GEN_TAC `S1:num->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `S2:num->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_SUM_IMAGE; RING_SUM_EQ; o_THM]]))));;
