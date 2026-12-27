(* ========================================================================= *)
(* Power bounds uniformly across a set of objects (singletons,               *)
(* monotonicity, pointwise products and powers), and the engine of the       *)
(* thermal system (TR_SCHANUEL_TENSOR_HEIGHT_ENGINE): an asymptotic span     *)
(* follows from financing, at every mass per unit, a purchase of a power of  *)
(* the target after an injective site map with extended weighted prices.     *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_uniform_bound k Is pr sl U a b                *)
(*                         the power bound at mass a and bill b for every    *)
(*                         object of U                                       *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_weights.ml).                   *)
(* - Weighted prices are the data Is, pr, sl of                              *)
(*   Tensor/tr_schanuel_tensor_height_powers.ml; products and powers of sets *)
(*   of objects are tr_schanuel_tensor_price_set_mul and                     *)
(*   tr_schanuel_tensor_price_set_pow of                                     *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml.                               *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_ENGINE has no hypothesis for the price laws:  *)
(*   its proof cites TR_SCHANUEL_TENSOR_PRICE_SPLICE and, for the            *)
(*   comparison of prices, TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES. The       *)
(*   target x is supported in a site set s0 of S; the menu V needs no        *)
(*   support condition. The function bb has the type                         *)
(*   ((S)layout#(idx->A)->real)->real and the quantifiers over i range over  *)
(*   the prices. In the finance hypothesis the site map f:S->T goes into     *)
(*   the type T of the theorem and is injective; the weighted prices are     *)
(*   indexed by the set of prices on S (tr_schanuel_tensor_price_price k);   *)
(*   that they extend the prices is the agreement of                         *)
(*   tr_schanuel_tensor_price_price_pull k (pr i) f with i on the objects    *)
(*   supported in s0; the set U is a subset of the objects.                  *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_PAD_LEMMA is a step of that proof.    *)
(* - Since the extended prices agree with the prices only on objects         *)
(*   supported in s0, the alphabet handed to TR_SCHANUEL_TENSOR_PRICE_SPLICE *)
(*   is the preimage of the redeemed alphabet restricted to objects          *)
(*   supported in s0                                                         *)
(*   (TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_WORD_UNMAP_ON_LEMMA).                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_weights.ml";;
needs "Tensor/tr_schanuel_tensor_price_composition.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let tr_schanuel_tensor_height_uniform_bound = new_definition
 `tr_schanuel_tensor_height_uniform_bound (k:A ring) (Is:I->bool)
     (pr:I->(S)layout#(idx->A)->real) (sl:I->real)
     (U:(S)layout#(idx->A)->bool) (a:real) (b:I->real) <=>
    !x. x IN U ==> tr_schanuel_tensor_height_power_bound k Is pr sl x a b`;;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_SINGLETON = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl x a b.
        tr_schanuel_tensor_height_power_bound k Is pr sl x a b
        ==> tr_schanuel_tensor_height_uniform_bound k Is pr sl {x} a b`,
  ASM_SIMP_TAC[tr_schanuel_tensor_height_uniform_bound; IN_SING]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MONO = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl U a a' b b'.
        tr_schanuel_tensor_height_uniform_bound k Is pr sl U a b /\ a <= a' /\
        (!i. i IN Is ==> b i <= b' i)
        ==> tr_schanuel_tensor_height_uniform_bound k Is pr sl U a' b'`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_uniform_bound;
    TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MONO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MUL = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl U V a a' b b'.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_uniform_bound k Is pr sl U a b /\
        tr_schanuel_tensor_height_uniform_bound k Is pr sl V a' b'
        ==> tr_schanuel_tensor_height_uniform_bound k Is pr sl
              (tr_schanuel_tensor_price_set_mul k U V) (a + a') (\i. b i + b' i)`,
  REWRITE_TAC[tr_schanuel_tensor_height_uniform_bound;
              TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_MUL THEN
  ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_POW = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl U a b n.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_uniform_bound k Is pr sl U a b
        ==> tr_schanuel_tensor_height_uniform_bound k Is pr sl
              (tr_schanuel_tensor_price_set_pow k U n) (&n * a) (\i. &n * b i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_set_pow; REAL_MUL_LZERO] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_SINGLETON THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_ONE];
    ASM_SIMP_TAC[tr_schanuel_tensor_price_set_pow; GSYM REAL_OF_NUM_SUC;
      TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_MUL;
      TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; REAL_ADD_RDISTRIB; REAL_MUL_LID]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_DUAL_UNMAP_ON_LEMMA = prove
 (`!(k:A ring) (As:(T)layout#(idx->A)->bool) (Bs:(S)layout#(idx->A)->bool)
    x (f:S->T) c b s.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s /\
        tr_schanuel_tensor_price_dual_bound k As c b
          (tr_schanuel_tensor_price_obj_map k f x) /\
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             ~(y = tr_schanuel_tensor_price_obj_zero k) /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET s /\
             tr_schanuel_tensor_price_obj_map k f y IN As
             ==> y IN Bs)
        ==> tr_schanuel_tensor_price_dual_bound k Bs c b x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE THEN
  EXISTS_TAC `{y:(S)layout#(idx->A) | y IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_map k (f:S->T) y IN As}` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNMAP]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_WORD_UNMAP_ON_LEMMA = prove
 (`!(k:A ring) (f:S->T) (g:T->S) (x:(S)layout#(idx->A))
    (Bl:num#((T)layout#(idx->A))->bool) m c b s.
        field k /\ (!a. a IN s ==> g (f a) = a) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s /\
        (!l z. (l,z) IN Bl ==> z IN tr_schanuel_tensor_price_obj k) /\
        tr_schanuel_tensor_price_dual_bound k
          (tr_schanuel_tensor_price_words k Bl m) c b
          (tr_schanuel_tensor_price_obj_map k f x)
        ==> tr_schanuel_tensor_price_dual_bound k
              (tr_schanuel_tensor_price_words k
                 {p | SND p IN tr_schanuel_tensor_price_obj k /\
                      tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET s /\
                      (FST p,tr_schanuel_tensor_price_obj_map k f (SND p)) IN Bl} m)
              c b x`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_DUAL_UNMAP_ON_LEMMA;
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORD_UNMAP_ON]);;

let TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_PAD_LEMMA = prove
 (`!(k:A ring) (Is:I->bool) (pr:I->(S)layout#(idx->A)->real) sl U a b
    (x:(S)layout#(idx->A)) J c e.
        number_field k /\ tr_schanuel_tensor_height_weighted_prices k Is pr sl /\
        U SUBSET tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_obj k /\ 0 < J /\
        tr_schanuel_tensor_height_uniform_bound k Is pr sl U (&J * a)
          (\i. &J * b i) /\
        tr_schanuel_tensor_price_asymptotic_span k
          (tr_schanuel_tensor_price_obj_pow k x J) U /\
        &0 < e
        ==> ?Al. FINITE Al /\
                 (!n y. (n,y) IN Al
                        ==> y IN tr_schanuel_tensor_price_obj k /\
                            tr_schanuel_tensor_height_power_bound k Is pr sl y
                              (&n * a) (\i. &n * b i)) /\
                 ?N. !n. N <= n
                         ==> tr_schanuel_tensor_price_dual_bound k
                               (tr_schanuel_tensor_price_words k Al (J * n))
                               (c * &(J * n)) (e * &(J * n))
                               (tr_schanuel_tensor_price_obj_pow k x (J * n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  UNDISCH_TAC `tr_schanuel_tensor_price_asymptotic_span k
                 (tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) J) U` THEN
  REWRITE_TAC[tr_schanuel_tensor_price_asymptotic_span] THEN
  DISCH_THEN(MP_TAC o SPECL [`c * &J`; `e * &J`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num#((S)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_pad J (B:num#((S)layout#(idx->A))->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_pad; FINITE_IMAGE];
    REWRITE_TAC[tr_schanuel_tensor_price_pad; IN_IMAGE; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num#((S)layout#(idx->A))` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:num#((S)layout#(idx->A))) IN
                  tr_schanuel_tensor_price_packets k U` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:(S)layout#(idx->A)` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_POWER_BOUND_RES THEN
    EXISTS_TAC `w:(S)layout#(idx->A)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Is:I->bool`; `pr:I->(S)layout#(idx->A)->real`;
                   `sl:I->real`; `U:(S)layout#(idx->A)->bool`; `&J * a`;
                   `\i:I. &J * (b:I->real) i`; `FST(p:num#((S)layout#(idx->A)))`]
      TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_BOUND_POW) THEN
    ASM_REWRITE_TAC[tr_schanuel_tensor_height_uniform_bound] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(S)layout#(idx->A)`) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL; REAL_ARITH `(j * m) * a = m * (j * a):real`];
    EXISTS_TAC `N:num` THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_OBJ_POW_MUL;
      TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO; TR_SCHANUEL_TENSOR_PRICE_WORDS_PAD;
      REAL_OF_NUM_MUL; REAL_MUL_ASSOC]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_ENGINE = prove
 (`!(k:A ring) (s0:S->bool) (x:(S)layout#(idx->A)) V
    (bb:((S)layout#(idx->A)->real)->real).
        number_field k /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET s0 /\
        V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V /\
        (!n. FINITE (tr_schanuel_tensor_price_set_pow k V n)) /\
        (!i. tr_schanuel_tensor_price_is_price k i ==> ?y. y IN V /\ bb i <= i y) /\
        (!a. ?J. 0 < J /\
                 ?(f:S->T) (pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real)
                  (sl:((S)layout#(idx->A)->real)->real).
                    (!u w. f u = f w ==> u = w) /\
                    tr_schanuel_tensor_height_weighted_prices k
                      (tr_schanuel_tensor_price_price k) pr sl /\
                    (!i y. tr_schanuel_tensor_price_is_price k i /\
                           y IN tr_schanuel_tensor_price_obj k /\
                           tr_schanuel_tensor_price_obj_supp k y SUBSET s0
                           ==> tr_schanuel_tensor_price_price_pull k (pr i) f y = i y) /\
                    ?U. U SUBSET tr_schanuel_tensor_price_obj k /\
                        tr_schanuel_tensor_height_uniform_bound k
                          (tr_schanuel_tensor_price_price k) pr sl U
                          (&J * a) (\i. &J * bb i) /\
                        tr_schanuel_tensor_price_asymptotic_span k
                          (tr_schanuel_tensor_price_obj_pow k
                             (tr_schanuel_tensor_price_obj_map k f x) J) U)
        ==> tr_schanuel_tensor_price_asymptotic_span k x V`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "budget") (LABEL_TAC "finance")))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  STRIP_ASSUME_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SPLICE THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "finance" (MP_TAC o SPEC
    `--(e / &2 + c + &2 * tr_tensor_bits
                            (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A)))))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:S->T` (X_CHOOSE_THEN
    `pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real`
    (X_CHOOSE_THEN `sl:((S)layout#(idx->A)->real)->real` MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ext")
      (X_CHOOSE_THEN `U:(T)layout#(idx->A)->bool` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `?g:T->S. !a. g (f a) = a` (X_CHOOSE_TAC `g:T->S`) THENL
   [ASM_REWRITE_TAC[GSYM INJECTIVE_LEFT_INVERSE]; ALL_TAC] THEN
  ABBREV_TAC `aa = --(e / &2 + c + &2 * tr_tensor_bits
                         (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A)))))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_schanuel_tensor_price_price k:((S)layout#(idx->A)->real)->bool`;
    `pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real`;
    `sl:((S)layout#(idx->A)->real)->real`; `U:(T)layout#(idx->A)->bool`;
    `aa:real`; `bb:((S)layout#(idx->A)->real)->real`;
    `tr_schanuel_tensor_price_obj_map k (f:S->T) (x:(S)layout#(idx->A))`;
    `J:num`; `c:real`; `e / &2`] TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_PAD_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN; REAL_HALF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Al:num#((T)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `N1:num` (LABEL_TAC "tickets"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `tr_schanuel_tensor_price_price k:((S)layout#(idx->A)->real)->bool`;
    `pr:((S)layout#(idx->A)->real)->(T)layout#(idx->A)->real`;
    `sl:((S)layout#(idx->A)->real)->real`;
    `Al:num#((T)layout#(idx->A))->bool`;
    `aa:real`; `bb:((S)layout#(idx->A)->real)->real`;
    `tr_schanuel_tensor_price_raw_map (f:S->T) (x:(S)layout#(idx->A))`;
    `c:real`; `e:real`] TR_SCHANUEL_TENSOR_HEIGHT_REDEEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW;
      tr_schanuel_tensor_price_raw_map; TR_TENSOR_LAYOUT_REL_MAP] THEN
    EXPAND_TAC "aa" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bl:num#((T)layout#(idx->A))->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "cheap")
        (X_CHOOSE_THEN `N2:num` (LABEL_TAC "upgrade")))))) THEN
  EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `{p:num#((S)layout#(idx->A)) |
       SND p IN tr_schanuel_tensor_price_obj k /\
       tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET s0 /\
       (FST p,tr_schanuel_tensor_price_obj_map k (f:S->T) (SND p)) IN Bl}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `tr_schanuel_tensor_price_alpha_pre k
                  (Bl:num#((T)layout#(idx->A))->bool) (f:S->T)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_ALPHA_FINITE_PRE THEN
      EXISTS_TAC `g:T->S` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[tr_schanuel_tensor_price_alpha_pre; SUBSET; IN_ELIM_THM]];
    SIMP_TAC[IN_ELIM_THM];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_BUY_OF_PRICES THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET;
                 TR_SCHANUEL_TENSOR_PRICE_LIVE_POW] THEN
    X_GEN_TAC `q:(S)layout#(idx->A)->real` THEN DISCH_TAC THEN
    USE_THEN "budget" (MP_TAC o C MATCH_MP
      (ASSUME `tr_schanuel_tensor_price_is_price k (q:(S)layout#(idx->A)->real)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tr_schanuel_tensor_price_obj_pow k (z0:(S)layout#(idx->A)) m` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_POW_MEM];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&m * (bb:((S)layout#(idx->A)->real)->real) q` THEN CONJ_TAC THENL
     [REMOVE_THEN "cheap" (MP_TAC o SPECL
        [`m:num`; `tr_schanuel_tensor_price_obj_map k (f:S->T) (y:(S)layout#(idx->A))`;
         `q:(S)layout#(idx->A)->real`]) THEN
      REMOVE_THEN "ext" (MP_TAC o SPECL
        [`q:(S)layout#(idx->A)->real`; `y:(S)layout#(idx->A)`]) THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_PULL_APPLY;
                   TR_SCHANUEL_TENSOR_PRICE_PRICE_SPEC];
      SUBGOAL_THEN `(z0:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_POW] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]];
    EXISTS_TAC `N1 + N2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_UNIFORM_WORD_UNMAP_ON_LEMMA THEN
    EXISTS_TAC `g:T->S` THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A))` THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SUPP_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_POW] THEN
    USE_THEN "upgrade" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `n:num` THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`1`; `J:num`; `n:num`] LE_MULT_RCANCEL) THEN ASM_ARITH_TAC;
      USE_THEN "tickets" MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;
