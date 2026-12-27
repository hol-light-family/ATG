(* ========================================================================= *)
(* One-sided pricing and residue recovery (section 9 of the abc paper). An   *)
(* upper price (abc_cost_upper_price) is a one-sided price: a cheapness      *)
(* predicate with exact rules (monotone, zero, products, restrictions,       *)
(* sums, n-ary products, wires); abc_cost_upper_price_has_mid is             *)
(* approximate joint midpoint convexity for formats of size at most n when   *)
(* the second endpoint width is at most w; abc_cost_upper_price_recovers     *)
(* ties an upper price over a residue field to a cold price on the number    *)
(* field, with one focus tensor; abc_cost_recovery is the input needed from  *)
(* the residue-price comparison.                                             *)
(*                                                                           *)
(*   abc_cost_upper_price k cheap        cheap is an upper price over k      *)
(*   abc_cost_upper_price_has_mid k cheap w n                                *)
(*                                       the midpoint convexity of cheap     *)
(*   abc_cost_upper_price_recovers f cheap w n k H red L TT                  *)
(*                                       cheap recovers the cold price H at  *)
(*                                       the focus tensor TT on L            *)
(*   abc_cost_recovery k H               the input from the residue-price    *)
(*                                       comparison                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* RH/rh_price_residue.ml).                                                  *)
(* - An upper price over k is its predicate                                  *)
(*   cheap:(real^2)layout->(idx->A)->real->bool (formats are finite sets of  *)
(*   idx) with abc_cost_upper_price k cheap, whose conjuncts are field k and *)
(*   the seven rules, each rule also a theorem:                              *)
(*   ABC_COST_UPPER_PRICE_MONO_PRIME, _ZERO, _TMUL_PRIME, _RES_PRIME, _SUM,  *)
(*   _TPI, _WIRE.                                                            *)
(* - Tensors are TT:idx->A; the rules that combine tensors (products,        *)
(*   restrictions, sums, n-ary products) assume the typing, values in        *)
(*   ring_carrier k on the format. The zero tensor is \x. ring_0 k. cheap    *)
(*   depends only on the values on the format for tensors in the carrier     *)
(*   (from the rule for restrictions: ABC_COST_UPPER_PRICE_CHEAP_CONGR in    *)
(*   ABC/abc_cost_upper_basic.ml).                                           *)
(* - Sums: the index set of the summands is a FINITE set J of idx in the     *)
(*   definition; ABC_COST_UPPER_PRICE_SUM states the rule for J of any       *)
(*   type. The logarithm of the number of summands (J may be empty) is       *)
(*   lib_rlog(&(CARD J)). n-ary products: the index set is likewise a        *)
(*   FINITE set J of idx in the definition and of any type in                *)
(*   ABC_COST_UPPER_PRICE_TPI; the layout and the tensor are                 *)
(*   tr_tensor_layout_pi J D and tr_tensor_tpi k J TT; the cost is sum J b.  *)
(*   Wires: the logarithm of the size of the format (X may be empty) is      *)
(*   lib_rlog(&(CARD X)).                                                    *)
(* - abc_cost_upper_price_has_mid: the sites of the layout L are in real^2   *)
(*   and are moved by pa, pb:real^2->real^2 (tr_tensor_layout_map); the      *)
(*   midpoint is \x. inv(&2) % pa x + inv(&2) % pb x. The tensor is in the   *)
(*   carrier. The size of the format is CARD (tr_tensor_layout_fmt L).       *)
(* - abc_cost_upper_price_recovers: the number field is a ring k:B ring,     *)
(*   its ring of integers is ring_of_integers k (same type), the residue     *)
(*   field is f:C ring, the reduction is red:B->C, the cold price is its     *)
(*   value function H; the reduction of a tensor TT is \x. red (TT x). The   *)
(*   predicate has three conjuncts (ABC_COST_UPPER_PRICE_RECOVERS_MID,       *)
(*   _RECOVERS_REDUCE, _RECOVERS_RECOVER); the typing (number_field k,       *)
(*   rh_cold_price k H, ring_homomorphism (ring_of_integers k,f) red,        *)
(*   abc_cost_upper_price f cheap, TT integral on the format) is assumed by  *)
(*   the users. The second conjunct quantifies over integral tensors U       *)
(*   (values in ring_carrier (ring_of_integers k) on the format). In the     *)
(*   third the set Y is not empty (~(Y = {})), the logarithm is log, and     *)
(*   the size of the format is CARD (tr_tensor_layout_fmt L).                *)
(* - abc_cost_recovery: the residue fields are integer_mod_ring p; for all   *)
(*   sufficiently large primes is ?N. !p. N <= p /\ prime p ==> ...; the     *)
(*   existence of an upper price is                                          *)
(*   ?cheap. abc_cost_upper_price (integer_mod_ring p) cheap /\ ...; the     *)
(*   tensor TT is integral on the format.                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_product_formula.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_upper_price = new_definition
 `abc_cost_upper_price (k:A ring)
                       (cheap:(real^2)layout->(idx->A)->real->bool) <=>
    field k /\
    (!L TT b b'. cheap L TT b /\ b <= b' ==> cheap L TT b') /\
    (!L b. cheap L (\x. ring_0 k) b) /\
    (!L M TT U b c.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
        cheap L TT b /\ cheap M U c
        ==> cheap (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT U)
                  (b + c)) /\
    (!L M TT U b.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b /\ tr_tensor_layout_res k L TT M U
        ==> cheap M U b) /\
    (!(J:idx->bool) s L TT b.
        FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> cheap L (TT i) b)
        ==> cheap L (\x. ring_sum k J (\i. TT i x))
                  (b + tr_tensor_flat_width s * lib_rlog(&(CARD J)))) /\
    (!(J:idx->bool) D TT b.
        FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt (D i)
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> cheap (D i) (TT i) (b i))
        ==> cheap (tr_tensor_layout_pi J D) (tr_tensor_tpi k J TT)
                  (sum J b)) /\
    (!pa pb X.
        FINITE X
        ==> cheap (tr_tensor_layout_wire pa pb X) (tr_tensor_wire k)
                  (dist(pa,pb) * lib_rlog(&(CARD X))))`;;

let abc_cost_upper_price_has_mid = new_definition
 `abc_cost_upper_price_has_mid (k:A ring)
       (cheap:(real^2)layout->(idx->A)->real->bool) (w:real) (n:num) <=>
    !(L:(real^2)layout) (pa:real^2->real^2) (pb:real^2->real^2)
     (TT:idx->A) (u:real) (v:real) (s:real^2->bool).
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap (tr_tensor_layout_map L pa) TT u /\
        cheap (tr_tensor_layout_map L pb) TT v /\
        FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp (tr_tensor_layout_map L pb) SUBSET s /\
        tr_tensor_flat_width s <= w /\
        CARD (tr_tensor_layout_fmt L) <= n
        ==> cheap (tr_tensor_layout_map L
                     (\x. inv(&2) % pa x + inv(&2) % pb x))
                  TT ((u + v + tr_tensor_flat_width s * log(&2)) / &2)`;;

let abc_cost_upper_price_recovers = new_definition
 `abc_cost_upper_price_recovers (f:C ring)
       (cheap:(real^2)layout->(idx->C)->real->bool) (w:real) (n:num)
       (k:B ring) (H:plane_price_b) (red:B->C)
       (L:(real^2)layout) (TT:idx->B) <=>
    abc_cost_upper_price_has_mid f cheap w n /\
    (!M U c.
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y IN ring_carrier (ring_of_integers k)) /\
        rh_bot_le (H M U) (SOME c)
        ==> cheap M (\y. red (U y)) c) /\
    (!(Y:idx->bool) pa pb c s.
        FINITE Y /\ ~(Y = {}) /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire pa pb Y))
              (tr_tensor_tmul f (\x. red (TT x)) (tr_tensor_wire f)) c /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        pa IN s /\ pb IN s /\ tr_tensor_flat_width s <= w /\
        CARD (tr_tensor_layout_fmt L) * CARD Y EXP 2 <= n
        ==> rh_bot_le (rh_bot_add (H L TT)
                         (SOME(dist(pa,pb) * log(&(CARD Y)))))
                      (SOME(c + tr_tensor_flat_width s * log(&2) + &1)))`;;

let abc_cost_recovery = new_definition
 `abc_cost_recovery (k:B ring) (H:plane_price_b) <=>
    !(L:(real^2)layout) (TT:idx->B) (w:real) (D:num).
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier (ring_of_integers k))
        ==> ?N. !p. N <= p /\ prime p
                    ==> !red. ring_homomorphism
                                (ring_of_integers k,integer_mod_ring p) red
                              ==> ?cheap. abc_cost_upper_price
                                            (integer_mod_ring p) cheap /\
                                          abc_cost_upper_price_recovers
                                            (integer_mod_ring p) cheap w
                                            (p EXP D) k H red L TT`;;

(* ------------------------------------------------------------------------- *)
(* The conjuncts of the definitions as theorems.                             *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_UPPER_PRICE_MONO_PRIME = prove
 (`!(k:A ring) cheap L TT b b'.
        abc_cost_upper_price k cheap /\ cheap L TT b /\ b <= b'
        ==> cheap L TT b'`,
  ASM_SMT_TAC[abc_cost_upper_price]);;

let ABC_COST_UPPER_PRICE_ZERO = prove
 (`!(k:A ring) cheap L b.
        abc_cost_upper_price k cheap ==> cheap L (\x. ring_0 k) b`,
  SIMP_TAC[abc_cost_upper_price]);;

let ABC_COST_UPPER_PRICE_TMUL_PRIME = prove
 (`!(k:A ring) cheap L M TT U b c.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
        cheap L TT b /\ cheap M U c
        ==> cheap (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT U) (b + c)`,
  ASM_SMT_TAC[abc_cost_upper_price]);;

let ABC_COST_UPPER_PRICE_RES_PRIME = prove
 (`!(k:A ring) cheap L M TT U b.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b /\ tr_tensor_layout_res k L TT M U
        ==> cheap M U b`,
  ASM_SMT_TAC[abc_cost_upper_price]);;

let ABC_COST_UPPER_PRICE_SUM = prove
 (`!(k:A ring) cheap (J:B->bool) s L TT b.
        abc_cost_upper_price k cheap /\
        FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> cheap L (TT i) b)
        ==> cheap L (\x. ring_sum k J (\i. TT i x))
                  (b + tr_tensor_flat_width s * lib_rlog(&(CARD J)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->B`) THEN
  ABBREV_TAC `N = CARD(J:B->bool)` THEN
  SUBGOAL_THEN `J = IMAGE (e:idx->B) (ixnums N) /\
                (!x y. x IN ixnums N /\ y IN ixnums N /\ e x = e y ==> x = y)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ; SURJ; IN_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th; o_DEF]) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ixnums N`; `s:real^2->bool`; `L:(real^2)layout`;
    `\m:idx. (TT:B->idx->A) ((e:idx->B) m)`; `b:real`] o
   el 5 o CONJUNCTS o REWRITE_RULE[abc_cost_upper_price]) THEN
  ASM_SMT_TAC[TR_BASIC_CARD_IXNUMS; TR_BASIC_FINITE_IXNUMS; IN_IMAGE]);;

let ABC_COST_UPPER_PRICE_TPI = prove
 (`!(k:A ring) cheap (J:B->bool) D TT b.
        abc_cost_upper_price k cheap /\
        FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt (D i)
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> cheap (D i) (TT i) (b i))
        ==> cheap (tr_tensor_layout_pi J D) (tr_tensor_tpi k J TT) (sum J b)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`{}:idx->bool`; `\i:idx. (D:B->(real^2)layout) ARB`;
      `\i:idx. (TT:B->idx->A) ARB`; `\i:idx. &0`] o
     el 6 o CONJUNCTS o REWRITE_RULE[abc_cost_upper_price]) THEN
    REWRITE_TAC[NOT_IN_EMPTY; FINITE_EMPTY; SUM_CLAUSES; tr_tensor_layout_pi;
                tr_tensor_tpi; TR_BASIC_IXPI_EMPTY; RING_PRODUCT_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `b:B->real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`D:B->(real^2)layout`; `TT:B->idx->A`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:B->real`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod ((D:B->(real^2)layout) a)
                                      (tr_tensor_layout_pi s D))
        ==> tr_tensor_tmul k ((TT:B->idx->A) a) (tr_tensor_tpi k s TT) p IN
            ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
                TR_BASIC_IN_IXPROD] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; RING_MUL; TR_TENSOR_TPI_APPLY;
      RING_PRODUCT; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cheap:(real^2)layout->(idx->A)->real->bool)
          (tr_tensor_layout_prod ((D:B->(real^2)layout) a)
                                 (tr_tensor_layout_pi s D))
          (tr_tensor_tmul k ((TT:B->idx->A) a) (tr_tensor_tpi k s TT))
          ((b:B->real) a + sum s b)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
                REWRITE_RULE[abc_cost_upper_price]) THEN
    ASM_SIMP_TAC[IN_INSERT; TR_TENSOR_TPI_APPLY; RING_PRODUCT];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
              REWRITE_RULE[abc_cost_upper_price]) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_prod ((D:B->(real^2)layout) a) (tr_tensor_layout_pi s D)`;
    `tr_tensor_tmul k ((TT:B->idx->A) a) (tr_tensor_tpi k s TT)`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL; RH_BASIC_PI_SPLIT_LOCAL;
    RH_BASIC_TPI_SPLIT]);;

let ABC_COST_UPPER_PRICE_WIRE = prove
 (`!(k:A ring) cheap pa pb X.
        abc_cost_upper_price k cheap /\ FINITE X
        ==> cheap (tr_tensor_layout_wire pa pb X) (tr_tensor_wire k)
                  (dist(pa,pb) * lib_rlog(&(CARD X)))`,
  SIMP_TAC[abc_cost_upper_price]);;

let ABC_COST_UPPER_PRICE_RECOVERS_MID = prove
 (`!(f:C ring) cheap w n (k:B ring) H red L TT.
        abc_cost_upper_price_recovers f cheap w n k H red L TT
        ==> abc_cost_upper_price_has_mid f cheap w n`,
  SIMP_TAC[abc_cost_upper_price_recovers]);;

let ABC_COST_UPPER_PRICE_RECOVERS_REDUCE = prove
 (`!(f:C ring) cheap w n (k:B ring) H red L TT M U c.
        abc_cost_upper_price_recovers f cheap w n k H red L TT /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y IN ring_carrier (ring_of_integers k)) /\
        rh_bot_le (H M U) (SOME c)
        ==> cheap M (\y. red (U y)) c`,
  REWRITE_TAC[abc_cost_upper_price_recovers] THEN MESON_TAC[]);;

let ABC_COST_UPPER_PRICE_RECOVERS_RECOVER = prove
 (`!(f:C ring) cheap w n (k:B ring) H red L TT (Y:idx->bool) pa pb c s.
        abc_cost_upper_price_recovers f cheap w n k H red L TT /\
        FINITE Y /\ ~(Y = {}) /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire pa pb Y))
              (tr_tensor_tmul f (\x. red (TT x)) (tr_tensor_wire f)) c /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s /\
        pa IN s /\ pb IN s /\ tr_tensor_flat_width s <= w /\
        CARD (tr_tensor_layout_fmt L) * CARD Y EXP 2 <= n
        ==> rh_bot_le (rh_bot_add (H L TT)
                         (SOME(dist(pa,pb) * log(&(CARD Y)))))
                      (SOME(c + tr_tensor_flat_width s * log(&2) + &1))`,
  REWRITE_TAC[abc_cost_upper_price_recovers] THEN MESON_TAC[]);;
