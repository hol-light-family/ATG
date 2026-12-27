(* ========================================================================= *)
(* Targets (products of wire and triple labels in the plane, with their      *)
(* nominal prices) and the robust label-price obstruction, the robust price  *)
(* (no discounted approximation of tensor powers of a target with small l1   *)
(* error and an expensive but highly divisible residual). No proposition     *)
(* names the robust price: it is the statement of                            *)
(* RH_PRICE_HEIGHT_TENSOR_ROBUST (Tensor/rh_price_tensor_height.ml).         *)
(*                                                                           *)
(*   tr_tensor_is_target L Y w    Y is a target on the layout L with the     *)
(*                                nominal price w (inductive)                *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_price.ml).                      *)
(* - Layouts are (real^2)layout (the plane is real^2 with the distance       *)
(*   dist).                                                                  *)
(* - The rules of tr_tensor_is_target: wire and triple on a finite nonempty  *)
(*   alphabet (a set of idx), product, pi over a finite index set of idx     *)
(*   (the derived rule TR_TENSOR_IS_TARGET_PI accepts index sets of any      *)
(*   type), and reindexing: a bijection e from the format of M onto the      *)
(*   format of L that matches the relations on the format, with U = TT o e   *)
(*   on the format of M. The reindexing rule with e the identity shows that  *)
(*   tr_tensor_is_target depends only on the values of the tensor on the     *)
(*   format.                                                                 *)
(* - The robust price: for all large n is ?N. !n. N <= n ==> ...; the        *)
(*   tensors Z and D are idx -> complex, their integrality conditions and    *)
(*   the l1 sum are stated on the format of tr_tensor_layout_pow L n (ixpow  *)
(*   of the format). It is the statement of RH_PRICE_HEIGHT_TENSOR_ROBUST    *)
(*   (Tensor/rh_price_tensor_height.ml) in this encoding, and also the       *)
(*   consequent of TR_TENSOR_ROBUST_ROBUST_PRICE (the same file).            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_price.ml";;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_TENSOR_IS_TARGET_RULES,TR_TENSOR_IS_TARGET_INDUCT,
    TR_TENSOR_IS_TARGET_CASES = new_inductive_definition
 `(!(a:real^2) b X.
      FINITE X /\ ~(X = {})
      ==> tr_tensor_is_target (tr_tensor_layout_wire a b X)
            (tr_tensor_wire complex_ring) (dist(a,b) * tr_tensor_bits X)) /\
  (!(a:real^2) b c X.
      FINITE X /\ ~(X = {})
      ==> tr_tensor_is_target (tr_tensor_layout_triple a b c X)
            (tr_tensor_triple complex_ring)
            (tr_tensor_perim3 dist a b c * tr_tensor_bits X)) /\
  (!L M TT U p q.
      tr_tensor_is_target L TT p /\ tr_tensor_is_target M U q
      ==> tr_tensor_is_target (tr_tensor_layout_prod L M)
            (tr_tensor_tmul complex_ring TT U) (p + q)) /\
  (!(J:idx->bool) D TT w.
      FINITE J /\ (!i. i IN J ==> tr_tensor_is_target (D i) (TT i) (w i))
      ==> tr_tensor_is_target (tr_tensor_layout_pi J D)
            (tr_tensor_tpi complex_ring J TT) (sum J w)) /\
  (!L M TT U w (e:idx->idx).
      tr_tensor_is_target L TT w /\
      BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
      (!s x y. x IN tr_tensor_layout_fmt M /\ y IN tr_tensor_layout_fmt M
               ==> (tr_tensor_layout_rel M s x y <=>
                    tr_tensor_layout_rel L s (e x) (e y))) /\
      (!x. x IN tr_tensor_layout_fmt M ==> U x = TT (e x))
      ==> tr_tensor_is_target M U w)`;;

let TR_TENSOR_IS_TARGET_PI_TRANSPORT = prove
 (`!(J:B->bool) (J':C->bool) g gi (D:B->(real^2)layout) TT w.
        FINITE J /\
        (!i. i IN J ==> g i IN J' /\ gi (g i) = i) /\
        (!j. j IN J' ==> gi j IN J /\ g (gi j) = j) /\
        tr_tensor_is_target (tr_tensor_layout_pi J' (\j. D (gi j)))
          (tr_tensor_tpi complex_ring J' (\j. TT (gi j))) w
        ==> tr_tensor_is_target (tr_tensor_layout_pi J D)
              (tr_tensor_tpi complex_ring J TT) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(J':C->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `J':C->bool = IMAGE g (J:B->bool)` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    TR_TENSOR_IS_TARGET_RULES)))) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_pi (J':C->bool) (\j. (D:B->(real^2)layout) (gi j))`;
    `tr_tensor_tpi complex_ring (J':C->bool)
       (\j. (TT:B->idx->complex) (gi j))`;
    `\x. ixfun (J':C->bool) (\j. ixapp (J:B->bool) x (gi j))`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_TENSORS_COMPLEX] THEN
  SUBGOAL_THEN
   `!x. x IN ixpi (J:B->bool)
               (\i. tr_tensor_layout_fmt ((D:B->(real^2)layout) i))
        ==> ixfun (J':C->bool) (\j. ixapp J x (gi j)) IN
            ixpi J' (\i. tr_tensor_layout_fmt (D (gi i)))`
  ASSUME_TAC THENL [TR_IX_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN REPEAT CONJ_TAC THENL
   [TR_IX_BIJ_TAC `\y. ixfun (J:B->bool) (\i. ixapp (J':C->bool) y (g i))`;
    ASM_SMT_TAC[];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `cproduct (J':C->bool) (\i. (TT:B->idx->complex) (gi i)
      (ixapp (J:B->bool) x (gi i)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `J':C->bool = IMAGE g (J:B->bool)` SUBST1_TAC THENL
       [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
      ASM_SMT_TAC[CPRODUCT_IMAGE; CPRODUCT_EQ; o_THM];
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]]]);;

(* ------------------------------------------------------------------------- *)
(* Derived rules and basic properties of targets.                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_IS_TARGET_PI = prove
 (`!(J:B->bool) (D:B->(real^2)layout) TT w.
        FINITE J /\ (!i. i IN J ==> tr_tensor_is_target (D i) (TT i) (w i))
        ==> tr_tensor_is_target (tr_tensor_layout_pi J D)
              (tr_tensor_tpi complex_ring J TT) (sum J w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:B->idx` (X_CHOOSE_TAC `gi:idx->B`) o
    MATCH_MP TR_TENSOR_SENSOR_TWO_IDX_CODE_LEMMA) THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:C`] TR_TENSOR_IS_TARGET_PI_TRANSPORT) THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (g:B->idx) J`; `g:B->idx`; `gi:idx->B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (J:B->bool) w = sum (IMAGE (g:B->idx) J) (\j. w ((gi:idx->B) j))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_IS_TARGET_RULES; FINITE_IMAGE; FORALL_IN_IMAGE]);;

let TR_TENSOR_IS_TARGET_POW = prove
 (`!(L:(real^2)layout) Y w n.
        tr_tensor_is_target L Y w
        ==> tr_tensor_is_target (tr_tensor_layout_pow L n)
              (tr_tensor_tpow complex_ring Y n) (w * &n)`,
  ASM_SMT_TAC[TR_TENSOR_IS_TARGET_PI; FINITE_NUMSEG_LT; SUM_CONST;
              CARD_NUMSEG_LT; tr_tensor_layout_pow; tr_tensor_tpow;
              REAL_MUL_SYM]);;

let TR_TENSOR_IS_TARGET_ZERO_OR_ONE = prove
 (`!(L:(real^2)layout) Y w.
        tr_tensor_is_target L Y w
        ==> !x. x IN tr_tensor_layout_fmt L ==> Y x = Cx(&0) \/ Y x = Cx(&1)`,
  MATCH_MP_TAC TR_TENSOR_IS_TARGET_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TENSORS_COMPLEX];
    ASM_SMT_TAC[TR_TENSOR_TENSORS_COMPLEX];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD;
                TR_TENSOR_TENSORS_COMPLEX; TR_BASIC_IXPAIR] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_TENSORS_COMPLEX;
                CPRODUCT_EQ_0; CPRODUCT_EQ_1; TR_BASIC_IXAPP_IN_IXPI];
    ASM_SMT_TAC[BIJ; INJ]]);;

let TR_TENSOR_IS_TARGET_EXISTS_ONE = prove
 (`!(L:(real^2)layout) Y w.
        tr_tensor_is_target L Y w
        ==> ?x. x IN tr_tensor_layout_fmt L /\ Y x = Cx(&1)`,
  MATCH_MP_TAC TR_TENSOR_IS_TARGET_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `a0:idx` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    EXISTS_TAC `ixpair a0 a0` THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IXPAIR_IN_IXPROD;
                 TR_TENSOR_TENSORS_COMPLEX; TR_BASIC_IXPAIR];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `a0:idx` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    EXISTS_TAC `ixpair a0 (ixpair a0 a0)` THEN
    ASM_SIMP_TAC[tr_tensor_layout_triple; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_REL_WIRE;
                 TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_TENSORS_COMPLEX;
                 TR_BASIC_IXPAIR];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_TENSOR_TENSORS_COMPLEX; TR_BASIC_IXPAIR; COMPLEX_MUL_LID];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `g:idx->idx`) THEN
    EXISTS_TAC `ixfun J (g:idx->idx)` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_TENSORS_COMPLEX;
                TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN; CPRODUCT_EQ_1];
    ASM_SMT_TAC[BIJ; SURJ]]);;

let TR_TENSOR_IS_TARGET_NONEMPTY = prove
 (`!(L:(real^2)layout) Y w.
        tr_tensor_is_target L Y w ==> ~(tr_tensor_layout_fmt L = {})`,
  SMT_TAC[TR_TENSOR_IS_TARGET_EXISTS_ONE]);;

let TR_TENSOR_WIRES_IS_TARGET = prove
 (`!W:(real^2)wires.
        tr_tensor_is_target (tr_tensor_wires_layout W)
          (tr_tensor_wires_tensor complex_ring W) (tr_tensor_wires_cost dist W)`,
  SMT_TAC[tr_tensor_wires_layout; tr_tensor_wires_tensor;
          tr_tensor_wires_cost; TR_TENSOR_WIRES_VALID;
          TR_TENSOR_IS_TARGET_RULES]);;
