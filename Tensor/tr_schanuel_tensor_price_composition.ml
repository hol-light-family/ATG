(* ========================================================================= *)
(* Amortized splicing and transactions. Rates (dual tickets at a fixed       *)
(* packet length with vanishing overhead), elastic replacement of all words  *)
(* of an alphabet, the splice principle (TR_SCHANUEL_TENSOR_PRICE_SPLICE,    *)
(* the splice law of the price laws), asymptotic spans from rates and        *)
(* restrictions, padding of alphabets, live menus, domination, the algebra   *)
(* of asymptotic orders (subsets, powers, transitivity, products, unions,    *)
(* buying), exact sum-of-restrictions supplies and transactions from exact   *)
(* supplies, and clearing a catalyst.                                        *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_rate k Al m x r     the rate r for x at the    *)
(*                                    packet length m, over Al               *)
(*   tr_schanuel_tensor_price_elastic k Al Bl r   the words of Bl are        *)
(*                                    replaced by words of Al at the rate r  *)
(*   tr_schanuel_tensor_price_pad j Al            Al with the lengths        *)
(*                                    multiplied by j                        *)
(*   tr_schanuel_tensor_price_dominated k U V     every member of U is a     *)
(*                                    restriction of a member of V           *)
(*   tr_schanuel_tensor_price_supplied k x V p    x is a sum, over an index  *)
(*                                    set of at most p bits, of              *)
(*                                    restrictions of members of V           *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml and                    *)
(* Tensor/tr_schanuel_tensor_price_duality.ml).                              *)
(* - The field is k:A ring with the hypothesis field k; objects are in       *)
(*   tr_schanuel_tensor_price_obj k; sets of objects are sets U with         *)
(*   U SUBSET tr_schanuel_tensor_price_obj k where it is used; alphabets     *)
(*   have objects as entries (hypothesis                                     *)
(*   !l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k where used).  *)
(* - For all large n is ?N. !n. N <= n ==> ...                               *)
(* - The unit set of objects is the singleton of                             *)
(*   tr_schanuel_tensor_price_obj_one k; powers and products of sets of      *)
(*   objects are tr_schanuel_tensor_price_set_pow and                        *)
(*   tr_schanuel_tensor_price_set_mul of                                     *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml.                               *)
(* - tr_schanuel_tensor_price_supplied: the index set J of the sum is a      *)
(*   finite nonempty set of idx, the summands t j are tensors on the format  *)
(*   of the representative with values in the carrier.                       *)
(* - TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_BUY holds for any site type   *)
(*   when the supports of x and of all of V lie in a finite site set t (for  *)
(*   a finite site type, take t = UNIV);                                     *)
(*   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RUN likewise.                 *)
(* Auxiliary lemmas (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_...): the algebra  *)
(* of objects and of sets of objects (powers, products, the AC laws,         *)
(* singletons, supports of products and powers);                             *)
(* TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_WORDS_PRUNE and _SPAN_PRUNE (an      *)
(* asymptotic span only needs packets supported in the support of x);        *)
(* _SUBSTITUTE_PRUNED (substitution of spans over pruned packets: the proof  *)
(* of transitivity of asymptotic orders uses it, since a restriction of an   *)
(* object supported in a finite site set need not be supported there);       *)
(* _PACKETS_OBJ, _SET_POW_SCALED, _OBJ_POW_ONE, _LE_MULT, _DIV_MUL_LE;       *)
(* _ORDER_INTRO (an asymptotic order into a live set is proved for nonzero   *)
(* spectators and targets, with the typing facts at hand); the tactical      *)
(* _SUPPLIED_THEN takes a supply apart.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 78 of the 84 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_duality.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: algebra of objects, sets of objects and supports.       *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_ZERO = prove
 (`!(k:A ring) n.
        1 <= n
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_zero k:(S)layout#(idx->A)) n =
            tr_schanuel_tensor_price_obj_zero k`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ZERO_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) x n.
        x IN U /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x n IN
            tr_schanuel_tensor_price_set_pow k U n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_ADD = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) m n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k x (m + n) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_pow k x m)
              (tr_schanuel_tensor_price_obj_pow k x n)`,
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_POW_ADD]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) m n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_pow k
              (tr_schanuel_tensor_price_obj_pow k x m) n =
            tr_schanuel_tensor_price_obj_pow k x (m * n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_ADD]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SYM = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k U V =
            tr_schanuel_tensor_price_set_mul k V U`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ASSOC = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k U
              (tr_schanuel_tensor_price_set_mul k V W) =
            tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_set_mul k U V) W`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC;
            TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ONE_RIGHT = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool).
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k W
              {tr_schanuel_tensor_price_obj_one k} = W`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_1 = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool).
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k W 1 = W`,
  SIMP_TAC[ONE; tr_schanuel_tensor_price_set_pow;
           TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_ADD = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool) a b.
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_set_pow k W a)
              (tr_schanuel_tensor_price_set_pow k W b) =
            tr_schanuel_tensor_price_set_pow k W (a + b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ONE_RIGHT;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ASSOC]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->bool) n m.
        W SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k
              (tr_schanuel_tensor_price_set_pow k W n) m =
            tr_schanuel_tensor_price_set_pow k W (n * m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_ADD]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_AC4 = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W Z.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        Z SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_set_mul k U V)
              (tr_schanuel_tensor_price_set_mul k W Z) =
            tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_set_mul k U W)
              (tr_schanuel_tensor_price_set_mul k V Z)`,
  REWRITE_TAC[SUBSET; EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_MUL_SWAP4]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_MUL = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V n.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k
              (tr_schanuel_tensor_price_set_mul k U V) n =
            tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_set_pow k U n)
              (tr_schanuel_tensor_price_set_pow k V n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_ONE;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_AC4;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SING = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        tr_schanuel_tensor_price_set_mul k {x} {y} =
        {tr_schanuel_tensor_price_obj_mul k x y}`,
  REWRITE_TAC[EXTENSION; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
  MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k {x} n =
            {tr_schanuel_tensor_price_obj_pow k x n}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_obj_mul k x y) SUBSET
            tr_schanuel_tensor_price_obj_supp k x UNION
            tr_schanuel_tensor_price_obj_supp k y`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_SET_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) t n y.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        (!x. x IN U ==> tr_schanuel_tensor_price_obj_supp k x SUBSET t) /\
        y IN tr_schanuel_tensor_price_set_pow k U n
        ==> tr_schanuel_tensor_price_obj_supp k y SUBSET t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE;
    TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        field k /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_supp k
              (tr_schanuel_tensor_price_obj_pow k x n) SUBSET
            tr_schanuel_tensor_price_obj_supp k x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_SET_POW; IN_SING;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_IMAGE = prove
 (`!(k:A ring) (f:S->S') (U:(S)layout#(idx->A)->bool) t.
        U SUBSET tr_schanuel_tensor_price_obj k /\ (!a. f a IN t)
        ==> !y. y IN IMAGE (tr_schanuel_tensor_price_obj_map k f) U
                ==> tr_schanuel_tensor_price_obj_supp k y SUBSET t`,
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Rates and elastic replacement.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_rate = new_definition
 `tr_schanuel_tensor_price_rate (k:A ring)
    (Al:num#((S)layout#(idx->A))->bool) m x r <=>
    !c e. &0 < c /\ &0 < e
          ==> ?D. FINITE D /\ D SUBSET Al /\
                  ?N. !n. N <= n
                          ==> tr_schanuel_tensor_price_dual_bound k
                                (tr_schanuel_tensor_price_words k D (m * n))
                                (c * &(m * n)) ((r + e) * &(m * n))
                                (tr_schanuel_tensor_price_obj_pow k x n)`;;

let tr_schanuel_tensor_price_elastic = new_definition
 `tr_schanuel_tensor_price_elastic (k:A ring)
    (Al:num#((S)layout#(idx->A))->bool) Bl r <=>
    !c e. &0 < c /\ &0 < e
          ==> ?D. FINITE D /\ D SUBSET Al /\
                  ?N0. !N. N0 <= N
                           ==> !n x. n <= N /\
                                     x IN tr_schanuel_tensor_price_words k Bl n
                                     ==> tr_schanuel_tensor_price_dual_bound k
                                           (tr_schanuel_tensor_price_words k D n)
                                           (c * &N) (r * &n + e * &N) x`;;

let TR_SCHANUEL_TENSOR_PRICE_ELASTIC_EMPTY = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) r.
        tr_schanuel_tensor_price_elastic k Al {} r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_elastic] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `{}:num#((S)layout#(idx->A))->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN EXISTS_TAC `0` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_ZERO; IN_SING] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`{tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)}`;
      `c * &N`; `&0`] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_REFL; REAL_LE_MUL];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_EMPTY; LE_1; NOT_IN_EMPTY]]);;

let TR_SCHANUEL_TENSOR_PRICE_ELASTIC_UNION = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl Cl r.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        (!l z. (l,z) IN Bl ==> z IN tr_schanuel_tensor_price_obj k) /\
        (!l z. (l,z) IN Cl ==> z IN tr_schanuel_tensor_price_obj k) /\
        tr_schanuel_tensor_price_elastic k Al Bl r /\
        tr_schanuel_tensor_price_elastic k Al Cl r /\ FINITE Cl
        ==> tr_schanuel_tensor_price_elastic k Al (Bl UNION Cl) r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (CONJUNCTS_THEN2 (LABEL_TAC "C")
      ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `Cl:num#((S)layout#(idx->A))->bool`]
    TR_SCHANUEL_TENSOR_PRICE_WORDS_LIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "la"))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_elastic] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "B" (MP_TAC o SPECL [`c + a:real`; `e / &2`] o
    REWRITE_RULE[tr_schanuel_tensor_price_elastic]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N1:num` (LABEL_TAC "t"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `D:num#((S)layout#(idx->A))->bool`]
    TR_SCHANUEL_TENSOR_PRICE_WORDS_LIGHT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lb"))) THEN
  REMOVE_THEN "C" (MP_TAC o SPECL [`c + b:real`; `e / &2`] o
    REWRITE_RULE[tr_schanuel_tensor_price_elastic]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N2:num` (LABEL_TAC "u"))))) THEN
  EXISTS_TAC `(D:num#((S)layout#(idx->A))->bool) UNION E` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  EXISTS_TAC `MAX N1 N2` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Bl:num#((S)layout#(idx->A))->bool`;
                 `Cl:num#((S)layout#(idx->A))->bool`; `n:num`;
                 `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_UNION) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(S)layout#(idx->A)` (X_CHOOSE_THEN
    `w:(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `N:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `y:(S)layout#(idx->A)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "u" (MP_TAC o SPEC `N:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`; `w:(S)layout#(idx->A)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    (w:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul (k:A ring)
       (tr_schanuel_tensor_price_words k (D:num#((S)layout#(idx->A))->bool) i)
       (tr_schanuel_tensor_price_words k (E:num#((S)layout#(idx->A))->bool) j)`;
    `c * &N`;
    `(r * &i + e / &2 * &N) + (r * &j + e / &2 * &N)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MUL THEN
    MAP_EVERY EXISTS_TAC [`a * &N`; `b * &N`] THEN
    ASM_REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MONO THEN
      EXISTS_TAC `a * &j` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `v:(S)layout#(idx->A)` THEN DISCH_TAC THEN
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MONO THEN
      EXISTS_TAC `b * &i` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORDS_MUL_UNION];
    REAL_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_ELASTIC = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x r.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_rate k Al m x r /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\ &0 <= r
        ==> tr_schanuel_tensor_price_elastic k Al {(m,x)} r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `x:(S)layout#(idx->A)`] o
    REWRITE_RULE[tr_schanuel_tensor_price_complete]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_SINGLE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "pow")))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_elastic] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?M. p < e * &M /\ 0 < M` STRIP_ASSUME_TAC THENL
   [X_CHOOSE_TAC `M:num`
     (SPEC `p:real` (MATCH_MP REAL_ARCH (ASSUME `&0 < e`))) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c * &M`; `e:real`] o
    REWRITE_RULE[tr_schanuel_tensor_price_rate]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N0:num` (LABEL_TAC "d"))))) THEN
  EXISTS_TAC `(D:num#((S)layout#(idx->A))->bool) UNION E` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  EXISTS_TAC `(M:num) * N0` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:(S)layout#(idx->A)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `x:(S)layout#(idx->A)`; `n:num`;
                 `y:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLETON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))) THEN
  ASM_CASES_TAC `(M:num) * j <= N` THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`tr_schanuel_tensor_price_words (k:A ring)
         (E:num#((S)layout#(idx->A))->bool) (m * j)`;
      `c * &N`; `p * &j`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ b <= c ==> b <= a + c`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(e * &M) * &j` THEN ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_OF_NUM_MUL;
      REAL_LE_LMUL];
    ALL_TAC] THEN
  REMOVE_THEN "d" (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((M:num) * j <= N)` THEN REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `(M:num) * N0` THEN ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_words (k:A ring)
       (D:num#((S)layout#(idx->A))->bool) (m * j)`;
    `(c * &M) * &(m * j)`; `(r + e) * &(m * j)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO THEN SET_TAC[];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `(M:num) * j` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[REAL_ADD_RDISTRIB; REAL_LE_LADD; REAL_LE_LMUL; REAL_OF_NUM_LE]]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_WORDS_INSERT_ZERO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) x n.
        tr_schanuel_tensor_price_words k ((0,x) INSERT Al) n =
        tr_schanuel_tensor_price_words k Al n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_words] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SMT_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_ELASTIC_OF = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl r.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        (!l z. (l,z) IN Bl ==> z IN tr_schanuel_tensor_price_obj k) /\
        tr_schanuel_tensor_price_complete k Al /\ &0 <= r /\ FINITE Bl /\
        (!m x. (m,x) IN Bl /\ 0 < m ==> tr_schanuel_tensor_price_rate k Al m x r)
        ==> tr_schanuel_tensor_price_elastic k Al Bl r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
                    f ==> a /\ b /\ c /\ d /\ e /\ g ==> h`] THEN
  SPEC_TAC(`Bl:num#((S)layout#(idx->A))->bool`,
           `Bl:num#((S)layout#(idx->A))->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_ELASTIC_EMPTY] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `x:(S)layout#(idx->A)`; `Bl:num#((S)layout#(idx->A))->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT; PAIR_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `tr_schanuel_tensor_price_elastic (k:A ring)
                   (Al:num#((S)layout#(idx->A))->bool) Bl r` THEN
    REWRITE_TAC[tr_schanuel_tensor_price_elastic;
                TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_WORDS_INSERT_ZERO];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[SET_RULE `(a:B) INSERT s = {a} UNION s`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ELASTIC_UNION;
    TR_SCHANUEL_TENSOR_PRICE_RATE_ELASTIC]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_LE_MULT = prove
 (`!a b:num. 0 < a ==> b <= a * b`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `b = 1 * b`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_MULTIPLES = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\
        (!c e. &0 < c /\ &0 < e
               ==> ?J. 0 < J /\
                       ?D. FINITE D /\ D SUBSET Al /\
                           ?N. !n. N <= n
                                   ==> tr_schanuel_tensor_price_dual_bound k
                                         (tr_schanuel_tensor_price_words k D
                                            (m * J * n))
                                         (c * &(m * J * n)) (e * &(m * J * n))
                                         (tr_schanuel_tensor_price_obj_pow k x
                                            (J * n)))
        ==> tr_schanuel_tensor_price_rate k Al m x (&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `x:(S)layout#(idx->A)`] o
    REWRITE_RULE[tr_schanuel_tensor_price_complete]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_SINGLE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "v")))) THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_LIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_rate; REAL_ADD_LID] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "h" (MP_TAC o SPECL [`&2 * c + a`; `e / &2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n0:num` (LABEL_TAC "t"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `D:num#((S)layout#(idx->A))->bool`]
    TR_SCHANUEL_TENSOR_PRICE_WORDS_LIGHT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lb"))) THEN
  SUBGOAL_THEN `?M. p * &J < e / &2 * &M` (X_CHOOSE_TAC `M:num`) THENL
   [MP_TAC(SPEC `e / &2` REAL_ARCH) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    MESON_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  EXISTS_TAC `(D:num#((S)layout#(idx->A))->bool) UNION E` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  EXISTS_TAC `n0 * J + J + M:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `J:num`] DIVISION) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC [`n = N DIV J`; `i = N MOD J`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o ONCE_REWRITE_RULE[MULT_SYM])
    ASSUME_TAC) THEN
  SUBGOAL_THEN `n0 <= n /\ 0 < n` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(J:num) * n0 < J * n` MP_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(J:num) <= J * n /\ J * n <= m * J * n /\ (N:num) <= m * N`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_LE_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:num) * J * n <= m * N /\ m * N <= 2 * (m * J * n) /\ (i:num) <= m * J * n /\
    (M:num) <= m * N /\ i <= J /\ m * J * n + m * i = m * N`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `2 * (m * J * n) = m * 2 * J * n`; LE_MULT_LCANCEL] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[LEFT_ADD_DISTRIB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_pow (k:A ring) (x:(S)layout#(idx->A)) N =
    tr_schanuel_tensor_price_obj_mul k
      (tr_schanuel_tensor_price_obj_pow k x (J * n))
      (tr_schanuel_tensor_price_obj_pow k x i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_ADD];
    ALL_TAC] THEN
  UNDISCH_THEN `N = (J:num) * n + i` (K ALL_TAC) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul (k:A ring)
       (tr_schanuel_tensor_price_words k (D:num#((S)layout#(idx->A))->bool)
          (m * J * n))
       (tr_schanuel_tensor_price_words k (E:num#((S)layout#(idx->A))->bool)
          (m * i))`;
    `c * &(m * N)`; `e / &2 * &(m * J * n) + p * &i`] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MUL THEN
    MAP_EVERY EXISTS_TAC [`a * &i`; `b * &(m * J * n)`] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_POW] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`tr_schanuel_tensor_price_words (k:A ring)
         (D:num#((S)layout#(idx->A))->bool) (m * J * n)`;
      `(&2 * c + a) * &(m * J * n)`; `e / &2 * &(m * J * n)`] THEN
    ASM_SIMP_TAC[SUBSET_REFL; REAL_LE_REFL] THEN
    SUBGOAL_THEN `c * &(m * N) <= c * (&2 * &(m * J * n)) /\
                  a * &i <= a * &(m * J * n)` MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_OF_NUM_MUL; REAL_OF_NUM_LE];
      REAL_ARITH_TAC];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORDS_MUL_UNION];
    SUBGOAL_THEN
     `e / &2 * &(m * J * n) <= e / &2 * &(m * N) /\
      p * &i <= p * &J /\ e / &2 * &M <= e / &2 * &(m * N)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; REAL_OF_NUM_LE];
      UNDISCH_TAC `p * &J < e / &2 * &M` THEN REAL_ARITH_TAC]]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_SPLICE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\
        (!c e. &0 < c /\ &0 < e
               ==> ?J. 0 < J /\
                       ?Bl. FINITE Bl /\
                            (!l z. (l,z) IN Bl
                                   ==> z IN tr_schanuel_tensor_price_obj k) /\
                            (!n y. (n,y) IN Bl /\ 0 < n
                                   ==> tr_schanuel_tensor_price_rate k Al n y e) /\
                            ?N. !n. N <= n
                                    ==> tr_schanuel_tensor_price_dual_bound k
                                          (tr_schanuel_tensor_price_words k Bl
                                             (m * J * n))
                                          (c * &(m * J * n)) (e * &(m * J * n))
                                          (tr_schanuel_tensor_price_obj_pow k x
                                             (J * n)))
        ==> tr_schanuel_tensor_price_rate k Al m x (&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_MULTIPLES THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "h" (MP_TAC o SPECL [`c:real`; `e / &3`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `Bl:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `N1:num` (LABEL_TAC "t")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `Al:num#((S)layout#(idx->A))->bool`;
                 `Bl:num#((S)layout#(idx->A))->bool`; `e / &3`]
    TR_SCHANUEL_TENSOR_PRICE_ELASTIC_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_elastic] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:real`; `e / &3`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N0:num` (LABEL_TAC "u"))))) THEN
  EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `D:num#((S)layout#(idx->A))->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `MAX N1 N0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REMOVE_THEN "t" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "u" (MP_TAC o SPEC `(m:num) * J * n`) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_words (k:A ring)
       (D:num#((S)layout#(idx->A))->bool) (m * J * n)`;
    `c * &(m * J * n)`;
    `e / &3 * &(m * J * n) +
     (e / &3 * &(m * J * n) + e / &3 * &(m * J * n))`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TRANS;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_LE_MULT]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_MONO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl m x r s.
        tr_schanuel_tensor_price_rate k Al m x r /\ Al SUBSET Bl /\ r <= s
        ==> tr_schanuel_tensor_price_rate k Bl m x s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_rate] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `D:num#((S)layout#(idx->A))->bool` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO; REAL_LE_RMUL]);;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_RATE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x r.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_single k Al m x (r * &m)
        ==> tr_schanuel_tensor_price_rate k Al m x r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Al:num#((S)layout#(idx->A))->bool`; `m:num`;
                 `x:(S)layout#(idx->A)`; `r * &m`]
         TR_SCHANUEL_TENSOR_PRICE_SINGLE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_rate] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `D:num#((S)layout#(idx->A))->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_words (k:A ring)
       (D:num#((S)layout#(idx->A))->bool) (m * n)`;
    `c * &(m * n)`; `(r * &m) * &n`] THEN
  ASM_SMT_TAC[REAL_OF_NUM_MUL; REAL_ADD_RDISTRIB; REAL_MUL_ASSOC;
    REAL_LE_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_ZERO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m.
        tr_schanuel_tensor_price_rate k Al m
          (tr_schanuel_tensor_price_obj_zero k) (&0)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_rate; FINITE_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_OF_EXACT = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\
        (!e. &0 < e
             ==> ?J. 0 < J /\
                     tr_schanuel_tensor_price_single k Al (m * J)
                       (tr_schanuel_tensor_price_obj_pow k x J)
                       (e * &(m * J)))
        ==> tr_schanuel_tensor_price_rate k Al m x (&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_MULTIPLES THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "h" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Al:num#((S)layout#(idx->A))->bool`; `(m:num) * J`;
                 `tr_schanuel_tensor_price_obj_pow (k:A ring)
                    (x:(S)layout#(idx->A)) J`;
                 `e * &((m:num) * J)`]
         TR_SCHANUEL_TENSOR_PRICE_SINGLE_POWERS) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "p")))) THEN
  EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `D:num#((S)layout#(idx->A))->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `0` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_MUL;
    MULT_ASSOC; REAL_MUL_ASSOC; REAL_OF_NUM_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_RATE_SUBSTITUTE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl m x.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        (!l z. (l,z) IN Bl ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_rate k Bl m x (&0) /\
        tr_schanuel_tensor_price_complete k Al /\ 0 < m /\
        (!n y. (n,y) IN Bl /\ 0 < n ==> tr_schanuel_tensor_price_rate k Al n y (&0))
        ==> tr_schanuel_tensor_price_rate k Al m x (&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "r") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")))))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_SPLICE THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "r" (MP_TAC o SPECL [`c:real`; `e:real`] o
    REWRITE_RULE[tr_schanuel_tensor_price_rate]) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `1` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RATE_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Asymptotic spans.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_BUY_IFF = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V.
        tr_schanuel_tensor_price_asymptotic_span k x V <=>
        tr_schanuel_tensor_price_rate k (tr_schanuel_tensor_price_packets k V) 1
          x (&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span;
              tr_schanuel_tensor_price_rate; MULT_CLAUSES; REAL_ADD_LID] THEN
  EQ_TAC THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO;
    REAL_LE_RMUL]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_ZERO = prove
 (`!(k:A ring) (V:(S)layout#(idx->A)->bool).
        tr_schanuel_tensor_price_asymptotic_span k
          (tr_schanuel_tensor_price_obj_zero k) V`,
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF;
              TR_SCHANUEL_TENSOR_PRICE_RATE_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MONO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) U V.
        tr_schanuel_tensor_price_asymptotic_span k x U /\ U SUBSET V
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`]) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PACKETS_MONO]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_RES = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        (?y. y IN V /\ tr_schanuel_tensor_price_obj_res k y x)
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF; TR_SCHANUEL_TENSOR_PRICE_SINGLE_RATE;
    REAL_MUL_LZERO; tr_schanuel_tensor_price_packets; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_SINGLE_ATOM; ARITH;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_1]);;

let tr_schanuel_tensor_price_pad = new_definition
 `tr_schanuel_tensor_price_pad (j:num) (Al:num#((S)layout#(idx->A))->bool) =
    IMAGE (\p. (j * FST p,SND p)) Al`;;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_PAD = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) j m.
        0 < j
        ==> tr_schanuel_tensor_price_words k Al m SUBSET
            tr_schanuel_tensor_price_words k (tr_schanuel_tensor_price_pad j Al)
              (j * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; tr_schanuel_tensor_price_words;
              tr_schanuel_tensor_price_pad; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_SMT_TAC[NSUM_LMUL; LT_MULT]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) l z.
        (l,z) IN tr_schanuel_tensor_price_packets k U
        ==> z IN tr_schanuel_tensor_price_obj k`,
  SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_PADDED = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V m.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span k x
          (tr_schanuel_tensor_price_set_pow k V m) /\ 0 < m
        ==> tr_schanuel_tensor_price_rate k (tr_schanuel_tensor_price_packets k V)
              m x (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_rate; REAL_ADD_LID] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c * &m`; `e * &m`] o
    REWRITE_RULE[tr_schanuel_tensor_price_asymptotic_span]) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_pad m
                (D:num#((S)layout#(idx->A))->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_pad; FINITE_IMAGE];
    REWRITE_TAC[tr_schanuel_tensor_price_pad; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:num#((S)layout#(idx->A))` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `p IN tr_schanuel_tensor_price_packets (k:A ring)
             (tr_schanuel_tensor_price_set_pow k
                (V:(S)layout#(idx->A)->bool) m)`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO; TR_SCHANUEL_TENSOR_PRICE_WORDS_PAD;
      REAL_OF_NUM_MUL; REAL_MUL_ASSOC]]);;

let TR_SCHANUEL_TENSOR_PRICE_SPLICE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!c e. &0 < c /\ &0 < e
               ==> ?J. 0 < J /\
                       ?Al. FINITE Al /\
                            (!m y. (m,y) IN Al
                                   ==> y IN tr_schanuel_tensor_price_obj k) /\
                            (!m y. (m,y) IN Al /\ 0 < m
                                   ==> tr_schanuel_tensor_price_asymptotic_span k y
                                         (tr_schanuel_tensor_price_set_pow k V m)) /\
                            ?N. !n. N <= n
                                    ==> tr_schanuel_tensor_price_dual_bound k
                                          (tr_schanuel_tensor_price_words k Al
                                             (J * n))
                                          (c * &(J * n)) (e * &(J * n))
                                          (tr_schanuel_tensor_price_obj_pow k x
                                             (J * n)))
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "h"))))) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_SPLICE THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_COMPLETE; ARITH;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "h" (MP_TAC o SPECL [`c:real`; `e:real`]) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RATE_MONO;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_PADDED]);;

(* ------------------------------------------------------------------------- *)
(* Transactions.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_LIVE_SINGLETON = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> tr_schanuel_tensor_price_live k {x}`,
  REWRITE_TAC[tr_schanuel_tensor_price_live; IN_SING] THEN MESON_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_LIVE_MUL = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k U /\ tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_live k (tr_schanuel_tensor_price_set_mul k U V)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_live; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_EQ_ZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_LIVE_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) n.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k U
        ==> tr_schanuel_tensor_price_live k (tr_schanuel_tensor_price_set_pow k U n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_live; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO]);;

let tr_schanuel_tensor_price_dominated = new_definition
 `tr_schanuel_tensor_price_dominated (k:A ring) (U:(S)layout#(idx->A)->bool) V <=>
    !x. x IN U ==> ?y. y IN V /\ tr_schanuel_tensor_price_obj_res k y x`;;

let TR_SCHANUEL_TENSOR_PRICE_DOMINATED_MAP = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V (f:S->S').
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dominated k U V
        ==> tr_schanuel_tensor_price_dominated k
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) V)`,
  REWRITE_TAC[tr_schanuel_tensor_price_dominated; SUBSET; FORALL_IN_IMAGE;
              EXISTS_IN_IMAGE] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_DOMINATED_OF_SUB = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        U SUBSET V /\ U SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_dominated k U V`,
  REWRITE_TAC[tr_schanuel_tensor_price_dominated; SUBSET] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL]);;

let TR_SCHANUEL_TENSOR_PRICE_DOMINATED_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V n.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dominated k U V
        ==> tr_schanuel_tensor_price_dominated k
              (tr_schanuel_tensor_price_set_pow k U n)
              (tr_schanuel_tensor_price_set_pow k V n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_DOMINATED_OF_SUB;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_set_pow; tr_schanuel_tensor_price_dominated;
    TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  X_GEN_TAC `w:(S)layout#(idx->A)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(S)layout#(idx->A)` (X_CHOOSE_THEN
    `b:(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:(S)layout#(idx->A)` o
    REWRITE_RULE[tr_schanuel_tensor_price_dominated]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:(S)layout#(idx->A)` o
    REWRITE_RULE[tr_schanuel_tensor_price_dominated]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                (a':(S)layout#(idx->A)) b'` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dominated k U V
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `f:S->idx`]
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) U`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) V`;
    `m:num`] TR_SCHANUEL_TENSOR_PRICE_DOMINATED_POW) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_DOMINATED_MAP;
    tr_schanuel_tensor_price_dominated] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(idx)layout#(idx->A)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(idx)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_RES THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET; SING_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                (s:(idx)layout#(idx->A)) y` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_SUB = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        field k /\ U SUBSET V /\ V SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DOMINATED_TX;
    TR_SCHANUEL_TENSOR_PRICE_DOMINATED_OF_SUB]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_SMALLER = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) U' V.
        tr_schanuel_tensor_price_asymptotic_order k U V /\ U' SUBSET U
        ==> tr_schanuel_tensor_price_asymptotic_order k U' V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    REWRITE_RULE[tr_schanuel_tensor_price_asymptotic_order]) THEN
  MAP_EVERY EXISTS_TAC [`t:idx->bool`; `x:(idx)layout#(idx->A)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) U'`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) U`;
    `m:num`] TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_MONO) THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V n.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V
        ==> tr_schanuel_tensor_price_asymptotic_order k
              (tr_schanuel_tensor_price_set_pow k U n)
              (tr_schanuel_tensor_price_set_pow k V n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_asymptotic_order;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RUN = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V x s z t.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V /\ x IN U /\
        s IN tr_schanuel_tensor_price_obj k /\
        z IN tr_schanuel_tensor_price_obj k /\
        FINITE t /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET t /\
        tr_schanuel_tensor_price_obj_supp k s SUBSET t /\
        tr_schanuel_tensor_price_obj_supp k z SUBSET t /\
        (!y. y IN V ==> tr_schanuel_tensor_price_obj_supp k y SUBSET t) /\
        tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_obj_mul k s x) z
        ==> tr_schanuel_tensor_price_asymptotic_span k z
              (tr_schanuel_tensor_price_set_mul k {s} V)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Fs = (@a:S. T) INSERT (t:S->bool)` THEN
  ABBREV_TAC `r = \a:S. if a IN (Fs:S->bool) then a else (@a:S. T)` THEN
  SUBGOAL_THEN
   `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->S))
          (V:(S)layout#(idx->A)->bool) = V /\
    (x:(S)layout#(idx->A)) IN
    IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (r:S->S)) U`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_FIX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `U:(S)layout#(idx->A)->bool`; `V:(S)layout#(idx->A)->bool`;
    `Fs:S->bool`; `r:S->S`; `1`; `x:(S)layout#(idx->A)`;
    `s:(S)layout#(idx->A)`; `z:(S)layout#(idx->A)`]
   TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_AT) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_1;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET; FINITE_INSERT]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_BUY = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V x t.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V /\ x IN U /\
        FINITE t /\ tr_schanuel_tensor_price_obj_supp k x SUBSET t /\
        (!y. y IN V ==> tr_schanuel_tensor_price_obj_supp k y SUBSET t)
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RUN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_SUPP_ONE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL; TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_WORDS_PRUNE = prove
 (`!(k:A ring) (D:num#((S)layout#(idx->A))->bool) t n y.
        field k /\
        (!l z. (l,z) IN D ==> z IN tr_schanuel_tensor_price_obj k) /\
        y IN tr_schanuel_tensor_price_words k D n /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_obj_supp k y SUBSET t
        ==> y IN tr_schanuel_tensor_price_words k
                   {p | p IN D /\
                        ~(SND p = tr_schanuel_tensor_price_obj_zero k) /\
                        tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET t} n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
     (X_CHOOSE_THEN `w:idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC)))
    STRIP_ASSUME_TAC))) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN; FINITE_DELETE;
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_DELETE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OF_DVD]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SPAN_PRUNE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) U.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span k x U
        ==> tr_schanuel_tensor_price_rate k
              {p | p IN tr_schanuel_tensor_price_packets k U /\
                   ~(SND p = tr_schanuel_tensor_price_obj_zero k) /\
                   tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET
                   tr_schanuel_tensor_price_obj_supp k x} 1 x (&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_rate] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:real`; `e:real`] o
    REWRITE_RULE[tr_schanuel_tensor_price_rate]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC
   `{p | p IN (D:num#((S)layout#(idx->A))->bool) /\
         ~(SND p = tr_schanuel_tensor_price_obj_zero (k:A ring)) /\
         tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET
         tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A))}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE THEN
  EXISTS_TAC `tr_schanuel_tensor_price_words (k:A ring)
                (D:num#((S)layout#(idx->A))->bool) (1 * n)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN] THEN
  X_GEN_TAC `y:(S)layout#(idx->A)` THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_WORDS_PRUNE THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUBSTITUTE_PRUNED = prove
 (`!(k:A ring) (z:(S)layout#(idx->A)) X Y.
        field k /\ z IN tr_schanuel_tensor_price_obj k /\
        X SUBSET tr_schanuel_tensor_price_obj k /\
        Y SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_span k z X /\
        tr_schanuel_tensor_price_live k Y /\
        (!n y. (n,y) IN tr_schanuel_tensor_price_packets k X /\ 0 < n /\
               ~(y = tr_schanuel_tensor_price_obj_zero k) /\
               tr_schanuel_tensor_price_obj_supp k y SUBSET
               tr_schanuel_tensor_price_obj_supp k z
               ==> tr_schanuel_tensor_price_asymptotic_span k y
                     (tr_schanuel_tensor_price_set_pow k Y n))
        ==> tr_schanuel_tensor_price_asymptotic_span k z Y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_SUBSTITUTE THEN
  EXISTS_TAC
   `{p | p IN tr_schanuel_tensor_price_packets (k:A ring)
                (X:(S)layout#(idx->A)->bool) /\
         ~(SND p = tr_schanuel_tensor_price_obj_zero k) /\
         tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET
         tr_schanuel_tensor_price_obj_supp k (z:(S)layout#(idx->A))}` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_COMPLETE;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SPAN_PRUNE; ARITH] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_PADDED]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SCALED = prove
 (`!(k:A ring) (s:(S)layout#(idx->A)) F m n.
        s IN tr_schanuel_tensor_price_obj k /\
        F SUBSET tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_set_pow k
              (tr_schanuel_tensor_price_set_mul k {s}
                 (tr_schanuel_tensor_price_set_pow k F m)) n =
            tr_schanuel_tensor_price_set_mul k
              {tr_schanuel_tensor_price_obj_pow k s n}
              (tr_schanuel_tensor_price_set_pow k F (m * n))`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_ORDER_INTRO = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!(t:idx->bool) (f:S->idx) m x s z W.
            x IN tr_schanuel_tensor_price_set_pow k
                   (IMAGE (tr_schanuel_tensor_price_obj_map k f) U) m /\
            FINITE t /\ ~(t = {}) /\ (!a. f a IN t) /\
            IMAGE (tr_schanuel_tensor_price_obj_map k f) U SUBSET
            tr_schanuel_tensor_price_obj k /\
            IMAGE (tr_schanuel_tensor_price_obj_map k f) V SUBSET
            tr_schanuel_tensor_price_obj k /\
            x IN tr_schanuel_tensor_price_obj k /\
            s IN tr_schanuel_tensor_price_obj k /\
            ~(s = tr_schanuel_tensor_price_obj_zero k) /\
            tr_schanuel_tensor_price_obj_supp k s SUBSET t /\
            z IN tr_schanuel_tensor_price_obj k /\
            ~(z = tr_schanuel_tensor_price_obj_zero k) /\
            tr_schanuel_tensor_price_obj_supp k z SUBSET t /\
            tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k s x) z /\
            tr_schanuel_tensor_price_set_mul k {s}
              (tr_schanuel_tensor_price_set_pow k
                 (IMAGE (tr_schanuel_tensor_price_obj_map k f) V) m) = W /\
            W SUBSET tr_schanuel_tensor_price_obj k /\
            tr_schanuel_tensor_price_live k W
            ==> tr_schanuel_tensor_price_asymptotic_span k z W)
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "h"))))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
      TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_LIVE_MUL; TR_SCHANUEL_TENSOR_PRICE_LIVE_SINGLETON;
    TR_SCHANUEL_TENSOR_PRICE_LIVE_POW; TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_TRANS = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V /\
        tr_schanuel_tensor_price_asymptotic_order k V W /\
        tr_schanuel_tensor_price_live k W
        ==> tr_schanuel_tensor_price_asymptotic_order k U W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "h") (CONJUNCTS_THEN2 (LABEL_TAC "g")
      ASSUME_TAC)))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_ORDER_INTRO THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`t:idx->bool`; `f:S->idx`; `m:num`; `x:(idx)layout#(idx->A)`;
    `s:(idx)layout#(idx->A)`; `z:(idx)layout#(idx->A)`;
    `Y:(idx)layout#(idx->A)->bool`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUBSTITUTE_PRUNED THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_set_mul (k:A ring) {s:(idx)layout#(idx->A)}
      (tr_schanuel_tensor_price_set_pow k
         (IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx)) V) m)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET; SING_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_asymptotic_order];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  EXPAND_TAC "Y" THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SCALED;
               TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET;
               tr_schanuel_tensor_price_packets; IN_ELIM_THM;
                 TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_asymptotic_order; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_LEFT = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V
        ==> tr_schanuel_tensor_price_asymptotic_order k
              (tr_schanuel_tensor_price_set_mul k W U)
              (tr_schanuel_tensor_price_set_mul k W V)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `f:S->idx`]
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_MUL;
    TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:(idx)layout#(idx->A)` (X_CHOOSE_THEN
    `b:(idx)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(a:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    (b:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    tr_schanuel_tensor_price_obj_supp k a SUBSET t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_SET_POW;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MONO THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_set_mul (k:A ring)
      {tr_schanuel_tensor_price_obj_mul k (s:(idx)layout#(idx->A)) a}
      (tr_schanuel_tensor_price_set_pow k
         (IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx)) V) m)` THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_asymptotic_order; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_MUL; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC;
      TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_RIGHT = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V
        ==> tr_schanuel_tensor_price_asymptotic_order k
              (tr_schanuel_tensor_price_set_mul k U W)
              (tr_schanuel_tensor_price_set_mul k V W)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SYM;
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_LEFT]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W Z.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        Z SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U V /\
        tr_schanuel_tensor_price_asymptotic_order k W Z /\
        tr_schanuel_tensor_price_live k (tr_schanuel_tensor_price_set_mul k V Z)
        ==> tr_schanuel_tensor_price_asymptotic_order k
              (tr_schanuel_tensor_price_set_mul k U W)
              (tr_schanuel_tensor_price_set_mul k V Z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_TRANS THEN
  EXISTS_TAC `tr_schanuel_tensor_price_set_mul (k:A ring)
                (V:(S)layout#(idx->A)->bool) W` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_RIGHT;
               TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL_LEFT]);;

let TR_SCHANUEL_TENSOR_PRICE_MEM_UNION_POW = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V m x.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_set_pow k (U UNION V) m
        ==> ?i j. i + j = m /\
                  x IN tr_schanuel_tensor_price_set_mul k
                         (tr_schanuel_tensor_price_set_pow k U i)
                         (tr_schanuel_tensor_price_set_pow k V j)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_SING;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ALL_TAC] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN
  REWRITE_TAC[tr_schanuel_tensor_price_set_pow;
              TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:(S)layout#(idx->A)` (X_CHOOSE_THEN `b:(S)layout#(idx->A)`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:(S)layout#(idx->A)`) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:(S)layout#(idx->A)`
     (X_CHOOSE_THEN `v:(S)layout#(idx->A)` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [IN_UNION]) THENL
   [MAP_EVERY EXISTS_TAC [`SUC i`; `j:num`] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    MAP_EVERY EXISTS_TAC [`i:num`; `SUC j`] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_UNION = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V W.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        W SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_asymptotic_order k U W /\
        tr_schanuel_tensor_price_asymptotic_order k V W /\
        tr_schanuel_tensor_price_live k W
        ==> tr_schanuel_tensor_price_asymptotic_order k (U UNION V) W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "h") (CONJUNCTS_THEN2 (LABEL_TAC "g")
      ASSUME_TAC)))))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_order] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `f:S->idx`]
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) U`;
    `IMAGE (tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)) V`;
    `m:num`; `x:(idx)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_MEM_UNION_POW) THEN
  ASM_SIMP_TAC[GSYM IMAGE_UNION] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_RUN THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul (k:A ring)
       (tr_schanuel_tensor_price_set_pow k
          (IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx)) U) i)
       (tr_schanuel_tensor_price_set_pow k
          (IMAGE (tr_schanuel_tensor_price_obj_map k f) V) j)`;
    `x:(idx)layout#(idx->A)`; `t:idx->bool`] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_MUL_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_ADD;
     TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MUL; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
     TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_POW;
     TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_MAP; TR_SCHANUEL_TENSOR_PRICE_LIVE_POW;
       TR_SCHANUEL_TENSOR_PRICE_LIVE_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:S->idx`]
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_IMAGE) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_SET_POW]);;

(* ------------------------------------------------------------------------- *)
(* Exact sum-of-restrictions supplies.                                       *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_supplied = new_definition
 `tr_schanuel_tensor_price_supplied (k:A ring) (x:(S)layout#(idx->A)) V p <=>
    ?r. tr_schanuel_tensor_price_raw k r /\
        tr_schanuel_tensor_price_raw_obj k r = x /\
        ?J:idx->bool.
          FINITE J /\ ~(J = {}) /\ tr_tensor_bits J <= p /\
          ?t:idx->idx->A.
            (!j i. j IN J /\ i IN tr_tensor_layout_fmt (FST r)
                   ==> t j i IN ring_carrier k) /\
            (!i. i IN tr_tensor_layout_fmt (FST r)
                 ==> SND r i = ring_sum k J (\j. t j i)) /\
            (!j. j IN J
                 ==> ?y. y IN V /\
                         tr_schanuel_tensor_price_obj_res k y
                           (tr_schanuel_tensor_price_raw_obj k (FST r,t j)))`;;

(* Takes a supply apart: chooses r, J, t, assumes their facts, gives the last one to ttac. *)
let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN r J t (ttac:thm_tactic) =
  X_CHOOSE_THEN r (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN J (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN t
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ttac)))))))));;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OF_MEM = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) U.
        x IN U /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_supplied k x U (&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  EXISTS_TAC `x:(S)layout#(idx->A)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `{ixunit}` THEN
  REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY] THEN CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_BITS_SUBSINGLETON; IN_SING; REAL_LE_REFL]; ALL_TAC] THEN
  EXISTS_TAC `\j:idx. SND (x:(S)layout#(idx->A))` THEN
  ASM_SMT_TAC[RING_SUM_SING; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y U V p q.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_supplied k x U p /\
        tr_schanuel_tensor_price_supplied k y V q
        ==> tr_schanuel_tensor_price_supplied k
              (tr_schanuel_tensor_price_obj_mul k x y)
              (tr_schanuel_tensor_price_set_mul k U V) (p + q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN
     `r:(S)layout#(idx->A)` `Is:idx->bool` `t:idx->idx->A` (LABEL_TAC "ty"))
   (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN
     `s:(S)layout#(idx->A)` `Js:idx->bool` `w:idx->idx->A`
     (LABEL_TAC "wy")))))) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_prod (k:A ring)
                (r:(S)layout#(idx->A)) s` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
               TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ] THEN
  EXISTS_TAC `ixprod (Is:idx->bool) Js` THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
               TR_TENSOR_BITS_PROD] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `\j:idx. tr_tensor_tmul (k:A ring)
                        ((t:idx->idx->A) (ixfst j)) ((w:idx->idx->A) (ixsnd j))` THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD;
              TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      RING_MUL];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_RING_SUM_IXPROD; TR_BASIC_IXPAIR; RING_MUL; RING_SUM_RMUL;
      RING_SUM; RING_SUM_EQ; RING_SUM_LMUL];
    MAP_EVERY X_GEN_TAC [`i:idx`; `j:idx`] THEN STRIP_TAC THEN
    REMOVE_THEN "ty" (MP_TAC o SPEC `i:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "wy" (MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y2:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                  (y1:(S)layout#(idx->A)) y2` THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; tr_schanuel_tensor_price_raw_prod;
      tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) U p m.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_supplied k x U p
        ==> tr_schanuel_tensor_price_supplied k
              (tr_schanuel_tensor_price_obj_pow k x m)
              (tr_schanuel_tensor_price_set_pow k U m) (p * &m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_supplied; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; tr_schanuel_tensor_price_set_pow;
     TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OF_MEM; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; tr_schanuel_tensor_price_set_pow;
    REAL_OF_NUM_SUC; REAL_ADD_LDISTRIB; TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MUL;
    TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MAP = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) U p (f:S->S').
        U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_supplied k x U p
        ==> tr_schanuel_tensor_price_supplied k
              (tr_schanuel_tensor_price_obj_map k f x)
              (IMAGE (tr_schanuel_tensor_price_obj_map k f) U) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN
     `r:(S)layout#(idx->A)` `J:idx->bool` `t:idx->idx->A` ASSUME_TAC)) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_map (f:S->S')
                (r:(S)layout#(idx->A))` THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
                  TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
                  TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_FMT] THEN
  EXISTS_TAC `J:idx->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `t:idx->idx->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->S')
                (y:(S)layout#(idx->A))` THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_map; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MAP;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_RES = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y U p.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_supplied k x U p /\
        tr_schanuel_tensor_price_obj_res k x y
        ==> tr_schanuel_tensor_price_supplied k y U p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN
     `r:(S)layout#(idx->A)` `J:idx->bool` `t:idx->idx->A` (LABEL_TAC "ty"))
   ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(S)layout#(idx->A)`; `y:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ) THEN
  ASM_REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a b. a IN tr_tensor_layout_fmt (FST(r:(S)layout#(idx->A))) /\
          b IN tr_tensor_layout_fmt (FST(y:(S)layout#(idx->A)))
          ==> (f:idx->A) (ixpair a b) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  EXISTS_TAC `y:(S)layout#(idx->A)` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `J:idx->bool` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\j b. ring_sum (k:A ring) (tr_tensor_layout_fmt (FST(r:(S)layout#(idx->A))))
            (\a. ring_mul k ((t:idx->idx->A) j a) ((f:idx->A) (ixpair a b)))` THEN
  REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (tr_tensor_layout_fmt (FST(r:(S)layout#(idx->A))))
        (\a. ring_sum k J
               (\j. ring_mul k ((t:idx->idx->A) j a) ((f:idx->A) (ixpair a b))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL];
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REMOVE_THEN "ty" (MP_TAC o SPEC `j:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:(S)layout#(idx->A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw (k:A ring)
      (FST(r:(S)layout#(idx->A)),(t:idx->idx->A) j) /\
    tr_schanuel_tensor_price_raw (k:A ring)
      (FST(y:(S)layout#(idx->A)),
       (\b. ring_sum k (tr_tensor_layout_fmt (FST r))
              (\a. ring_mul k (t j a) ((f:idx->A) (ixpair a b)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_obj (k:A ring)
                (FST(r:(S)layout#(idx->A)),(t:idx->idx->A) j)` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    TR_TENSOR_LAYOUT_RES_KERNEL]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_SINGLE = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V m p.
        field k /\ V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_supplied k x
          (tr_schanuel_tensor_price_set_pow k V m) p /\ 0 < m
        ==> tr_schanuel_tensor_price_single k
              (tr_schanuel_tensor_price_packets k V) m x p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_supplied] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
   (TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPPLIED_THEN
     `r:(S)layout#(idx->A)` `J:idx->bool` `t:idx->idx->A` (LABEL_TAC "ty"))
   ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_packets (k:A ring) (V:(S)layout#(idx->A)->bool)`;
    `tr_tensor_bits (J:idx->bool) + &0`] THEN
  REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  EXPAND_TAC "x" THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw_obj (k:A ring) (r:(S)layout#(idx->A)) =
    tr_schanuel_tensor_price_raw_obj k (FST r,SND r)`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_SUM THEN
  MAP_EVERY EXISTS_TAC [`t:idx->idx->A`; `\j:idx. ring_1 k:A`] THEN
  ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_SINGLE_ATOM;
      TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_packets; IN_ELIM_THM];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID]]);;

let TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OVERHEAD = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        field k /\ x IN tr_schanuel_tensor_price_obj k
        ==> ?R. &0 <= R /\
                tr_schanuel_tensor_price_supplied k x
                  {tr_schanuel_tensor_price_obj_one k} R`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):
                       (S)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_RES;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OF_MEM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  SUBGOAL_THEN
   `!i. i IN tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))
        ==> SND x i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_bits (tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A))))` THEN
  REWRITE_TAC[TR_TENSOR_BITS_NONNEG; tr_schanuel_tensor_price_supplied] THEN
  EXISTS_TAC `x:(S)layout#(idx->A)` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A)))` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE; REAL_LE_REFL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE];
    ALL_TAC] THEN
  EXISTS_TAC `\j i. ring_mul (k:A ring) (SND(x:(S)layout#(idx->A)) j)
                      (if j = i then ring_1 k else ring_0 k)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (tr_tensor_layout_fmt (FST(x:(S)layout#(idx->A))))
        (\j. if j = i then SND x i else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)` THEN
    REWRITE_TAC[IN_SING] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO; tr_schanuel_tensor_price_raw] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01];
      ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST;
      TR_TENSOR_LAYOUT_PURE_EQ; TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST]]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_DIV_MUL_LE = prove
 (`!e m. &0 < e ==> e / (&m + &1) * &m <= e`,
  ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_MUL_SYM;
    REAL_LE_LDIV_EQ]);;

let TR_SCHANUEL_TENSOR_PRICE_TX_OF_EXACT = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) V.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!e. &0 < e
             ==> ?n. 0 < n /\
                     tr_schanuel_tensor_price_supplied k
                       (tr_schanuel_tensor_price_obj_pow k x n)
                       (tr_schanuel_tensor_price_set_pow k V n) (e * &n))
        ==> tr_schanuel_tensor_price_asymptotic_order k {x} V`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "h"))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_ORDER_INTRO THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  MAP_EVERY X_GEN_TAC
   [`t:idx->bool`; `f:S->idx`; `m:num`; `y:(idx)layout#(idx->A)`;
    `s:(idx)layout#(idx->A)`; `z:(idx)layout#(idx->A)`;
    `W:(idx)layout#(idx->A)->bool`] THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING;
               IN_SING; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN DISCH_THEN SUBST_ALL_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `fx = tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)
                     (x:(S)layout#(idx->A))` THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_OF_EXACT THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_COMPLETE; ARITH;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "h" (MP_TAC o SPEC `e / (&m + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &m + &1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_packets (k:A ring)
       (W:(idx)layout#(idx->A)->bool)`;
    `&0 + (e / (&m + &1) * &n) * &m`] THEN
  REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ADD_LID; REAL_ARITH `(a * b) * c = (a * c) * b`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POS; TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_DIV_MUL_LE]] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_SINGLE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_RES THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_obj_pow (k:A ring)
      (tr_schanuel_tensor_price_obj_mul k (s:(idx)layout#(idx->A))
         (tr_schanuel_tensor_price_obj_pow k fx m)) n` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_POW;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SCALED;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_MUL; TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OF_MEM;
    TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW; TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_POW;
    TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW; TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Clearing a catalyst.                                                      *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_ONE = prove
 (`!(k:A ring) n.
        tr_schanuel_tensor_price_obj_pow k
          (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) n =
        tr_schanuel_tensor_price_obj_one k`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
               TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID]);;

let TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_OF_ITERATES = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V g.
        field k /\ U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        g IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!d. 0 < d
             ==> ?j. 0 < j /\
                     tr_schanuel_tensor_price_asymptotic_order k
                       (tr_schanuel_tensor_price_set_pow k U (d * j))
                       (tr_schanuel_tensor_price_set_mul k
                          (tr_schanuel_tensor_price_set_pow k V (d * j))
                          (tr_schanuel_tensor_price_set_pow k {g} j)))
        ==> tr_schanuel_tensor_price_asymptotic_order k U V`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")))))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_ORDER_INTRO THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `f:S->idx`]
    TR_SCHANUEL_TENSOR_PRICE_BASIC_IMAGE_SUBSET) THEN
  ABBREV_TAC `g' = tr_schanuel_tensor_price_obj_map (k:A ring) (f:S->idx)
                     (g:(S)layout#(idx->A))` THEN
  SUBGOAL_THEN `(g':(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g':(idx)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OVERHEAD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hr"))) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_BUY_IFF] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RATE_SPLICE THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_LIVE_COMPLETE; ARITH;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?d. 0 < d /\ R * &m <= e * &d` STRIP_ASSUME_TAC THENL
   [X_CHOOSE_TAC `d:num`
     (SPEC `R * &m` (MATCH_MP REAL_ARCH (ASSUME `&0 < e`))) THEN
    ASM_SMT_TAC[REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  REMOVE_THEN "h" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "o"))) THEN
  ABBREV_TAC `kk = (d:num) * j` THEN
  SUBGOAL_THEN `0 < kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN ASM_SIMP_TAC[LT_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_asymptotic_span (k:A ring)
      (tr_schanuel_tensor_price_obj_pow k (z:(idx)layout#(idx->A)) kk)
      (tr_schanuel_tensor_price_set_mul k
         (tr_schanuel_tensor_price_set_pow k (W:(idx)layout#(idx->A)->bool) kk)
         (tr_schanuel_tensor_price_set_pow k {g':(idx)layout#(idx->A)} (j * m)))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `tr_schanuel_tensor_price_set_mul (k:A ring)
        (tr_schanuel_tensor_price_set_pow k (W:(idx)layout#(idx->A)->bool) kk)
        (tr_schanuel_tensor_price_set_pow k {g':(idx)layout#(idx->A)} (j * m)) =
      tr_schanuel_tensor_price_set_mul k
        {tr_schanuel_tensor_price_obj_pow k (s:(idx)layout#(idx->A)) kk}
        (tr_schanuel_tensor_price_set_pow k
           (IMAGE (tr_schanuel_tensor_price_obj_map k (f:S->idx))
              (tr_schanuel_tensor_price_set_mul k
                 (tr_schanuel_tensor_price_set_pow k V kk)
                 (tr_schanuel_tensor_price_set_pow k {g} j))) m)`
    SUBST1_TAC THENL
     [EXPAND_TAC "W" THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SCALED;
                   TR_SCHANUEL_TENSOR_PRICE_BASIC_SET_MUL_IMAGE;
                   TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SING_SUBSET;
                   TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE; IMAGE_CLAUSES] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_MUL;
        TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SING_SUBSET;
        TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW;
        TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ASSOC;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN];
      ALL_TAC] THEN
    REMOVE_THEN "o" (MATCH_MP_TAC o
      REWRITE_RULE[tr_schanuel_tensor_price_asymptotic_order]) THEN
    MAP_EVERY EXISTS_TAC
     [`t:idx->bool`;
      `tr_schanuel_tensor_price_obj_pow (k:A ring) (x:(idx)layout#(idx->A)) kk`] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_SET_POW_IMAGE;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW;
        TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM;
        TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_POW;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_MUL_POW; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_POW;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span] THEN
  DISCH_THEN(MP_TAC o SPECL [`c * &kk`; `e * &kk`]) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((idx)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `kk:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_pad kk
                (D:num#((idx)layout#(idx->A))->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_pad; FINITE_IMAGE];
    ASM_SMT_TAC[tr_schanuel_tensor_price_pad; IN_IMAGE;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ];
    ALL_TAC;
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN ASM_SMT_TAC[MULT_CLAUSES;
      TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO; TR_SCHANUEL_TENSOR_PRICE_WORDS_PAD;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_MUL; REAL_OF_NUM_MUL;
        REAL_MUL_ASSOC]] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_pad; IN_IMAGE] THEN
  ONCE_REWRITE_TAC[EXISTS_PAIR_THM] THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num`
    (X_CHOOSE_THEN `v:(idx)layout#(idx->A)` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  UNDISCH_THEN `n = (kk:num) * i` SUBST_ALL_TAC THEN
  UNDISCH_THEN `y:(idx)layout#(idx->A) = v` SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(v:(idx)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
    ?w1. w1 IN tr_schanuel_tensor_price_set_pow (k:A ring)
                 (W:(idx)layout#(idx->A)->bool) (kk * i) /\
         tr_schanuel_tensor_price_obj_res k
           (tr_schanuel_tensor_price_obj_mul k w1
              (tr_schanuel_tensor_price_obj_pow k (g':(idx)layout#(idx->A))
                 ((j * m) * i)))
           (v:(idx)layout#(idx->A))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sub" (MP_TAC o SPEC `i:num,v:(idx)layout#(idx->A)` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM;
      TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_MUL;
                 TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; SING_SUBSET;
                 TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_POW;
                 TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING;
                 TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_RATE THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_PACKETS_OBJ] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_packets (k:A ring)
       (W:(idx)layout#(idx->A)->bool)`;
    `&0 + R * &((j * m) * i)`] THEN
  REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_SINGLE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_RES THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring)
                  (w1:(idx)layout#(idx->A))
                  (tr_schanuel_tensor_price_obj_pow k (g':(idx)layout#(idx->A))
                     ((j * m) * i))` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET] THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_set_pow (k:A ring)
        (W:(idx)layout#(idx->A)->bool) (kk * i) =
      tr_schanuel_tensor_price_set_mul k
        (tr_schanuel_tensor_price_set_pow k W (kk * i))
        (tr_schanuel_tensor_price_set_pow k
           {tr_schanuel_tensor_price_obj_one k} ((j * m) * i))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING;
                   TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
                   TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_ONE;
                   TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_MUL_ONE_RIGHT;
                   TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_MUL;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
        TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_OF_MEM; TR_SCHANUEL_TENSOR_PRICE_SUPPLIED_POW];
    ALL_TAC] THEN
  EXPAND_TAC "kk" THEN
  REWRITE_TAC[REAL_ADD_LID; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `(R * &m) * (&j * &i) <= (e * &d) * (&j * &i)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
    REAL_ARITH_TAC]);;
