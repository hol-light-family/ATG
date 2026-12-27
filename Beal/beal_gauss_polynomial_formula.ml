(* ========================================================================= *)
(* The product formula inequality of a Gauss system for a profile (a         *)
(* function of a price and of weights of the variables), anchored at a real  *)
(* number: its transfer along a comparison of profiles                       *)
(* (BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER), its stability under limits      *)
(* (BEAL_GAUSS_PF_LIMIT, BEAL_GAUSS_PF_EPS), and its proof for monomial      *)
(* profiles (BEAL_GAUSS_CORE_PF_MON, from the core) and for polynomial       *)
(* profiles (BEAL_GAUSS_CORE_PF_POLY, by extraction of a coefficient of a    *)
(* tensor power and the Cauchy estimate).                                    *)
(*                                                                           *)
(*   :beal_gparams                 the type of the parameters, with validity *)
(*                                 beal_gauss_params k d                     *)
(*   beal_gauss_params_v d, _t d, _w d, _w1 d, _w2 d, _q d                   *)
(*                                 the components                            *)
(*   beal_gauss_params_radius d sg j                                         *)
(*                                 the radius of the variable j at sg        *)
(*   beal_gauss_polynomial_formula k S d M f c                               *)
(*                                 the inequality for the profile f,         *)
(*                                 anchored at c                             *)
(*   beal_gauss_bounded k S f      the boundedness of a profile              *)
(*   beal_gauss_system_mon_prof S L TT m                                     *)
(*                                 the monomial profile                      *)
(*   beal_gauss_system_poly_prof ka nu S L P                                 *)
(*                                 the polynomial profile                    *)
(*   BEAL_GAUSS_CORE_BDD_REAL, _BOUNDED_MON, _BOUNDED_POLY                   *)
(*                                 boundedness of the real prices and of the *)
(*                                 two profiles                              *)
(*                                                                           *)
(* Encoding (systems, cores: Beal/beal_gauss_system.ml,                      *)
(* Beal/beal_gauss_core.ml; polynomial tensors, beal_gauss_poly_arch,        *)
(* beal_gauss_poly: Beal/beal_gauss_arch.ml,                                 *)
(* Beal/beal_gauss_coefficients.ml).                                         *)
(* - The parameters are the tuple d = (V,t,w,w1,w2,q) : beal_gparams with    *)
(*   the type variables K and V (the type of the variables, or the type of   *)
(*   which the set nu is a subset); the set V of finite places is a finite   *)
(*   subset of tr_arith_fin_place k; w1, w2 are functions on K->complex of   *)
(*   which the values at the elements of complex_embeddings k matter. The    *)
(*   validity predicate beal_gauss_params k d has the typing of V and the    *)
(*   conditions &0 < t, &0 <= q;                                             *)
(*   BEAL_GAUSS_PARAMS_CLAUSES gives the components of an explicit tuple,    *)
(*   BEAL_GAUSS_EXISTENCE_RADIUS its radius.                                 *)
(* - A profile is f:beal_pmb->(V->real)->real (no constant for the type): a  *)
(*   function of ALL prices of the type B of the system; the statements use  *)
(*   it at the price models on the field of the system (the cold price and   *)
(*   the laboratory prices); a quantification over the prices of the system  *)
(*   is over p with beal_cone_price_model p /\ beal_cone_pm_ring p =         *)
(*   beal_gauss_system_ring S.                                               *)
(* - beal_gauss_polynomial_formula: the weight of a place is                 *)
(*   tr_arith_place_weight k (INR v); the expectation over the embeddings is *)
(*   the sum over complex_embeddings k divided by its cardinal;              *)
(*   beal_gauss_system_mean S v t is applied to a function on the samples    *)
(*   (used on beal_gauss_system_omega S v t). The constants take k.          *)
(* - beal_gauss_bounded: for the finite places v, all real t and all         *)
(*   weights w.                                                              *)
(* - beal_gauss_system_mon_prof and beal_gauss_system_poly_prof take the     *)
(*   price and the weights as their last arguments, so that the profile is   *)
(*   the partial application. beal_gauss_system_poly_prof needs the field ka *)
(*   and the set nu of the variables (for the evaluation at the generic      *)
(*   variables).                                                             *)
(* - BEAL_GAUSS_PF_LIMIT: the limit is along a net l:(I)net with             *)
(*   ~trivial_limit l; the family of profiles is F' (F is a constant of      *)
(*   HOL); the hypotheses on the embeddings and on the places are for        *)
(*   sg IN complex_embeddings k and v IN tr_arith_fin_place k.               *)
(*   BEAL_GAUSS_PF_EPS: the limit for e to 0 from above is along             *)
(*   atreal (&0) within {e | &0 < e} (as in Beal/beal_gauss_zoom.ml).        *)
(* - BEAL_GAUSS_CORE_PF_MON: the exponent is m:V->num with                   *)
(*   FINITE (monomial_vars m). BEAL_GAUSS_CORE_PF_POLY: the variables are a  *)
(*   finite set nu:idx->bool (it uses BEAL_GAUSS_GOOD_EXTRACT, which is      *)
(*   about the finite sets of idx); that P is not zero is existential on the *)
(*   format; integrality is P x IN beal_gauss_int_poly ka nu.                *)
(* - BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER: n is a REAL number (&0 < n).    *)
(* - The typing is explicit: beal_gauss_system k ka i S,                     *)
(*   beal_gauss_params k d, the tensors typed on the format.                 *)
(*   BEAL_GAUSS_CORE_BDD_REAL has no typing of the system.                   *)
(* Inputs: Beal/beal_gauss_arch.ml (beal_gauss_poly_arch,                    *)
(* BEAL_GAUSS_POLY_ARCH_POW, _POLY_ARCH_CAUCHY) and                          *)
(* Beal/beal_gauss_coefficients.ml (beal_gauss_poly, beal_gauss_power_coeff, *)
(* BEAL_GAUSS_GOOD_EXTRACT, BEAL_GAUSS_INT_COEFF_POW); through them          *)
(* Beal/beal_gauss_core.ml (beal_gauss_core and its conditions),             *)
(* Beal/beal_gauss_lift.ml (beal_gauss_good), Beal/beal_gauss_monomial.ml    *)
(* (beal_gauss_wt), Beal/beal_mean_regular.ml, Beal/beal_mean_basic.ml.      *)
(* Lemmas of the proofs: BEAL_GAUSS_POLYNOMIAL_FORMULA_WT_RADIUS (the weight *)
(* of an exponent at the radius, for BEAL_GAUSS_CORE_PF_MON),                *)
(* BEAL_GAUSS_POLYNOMIAL_FORMULA_TPOW (the values of a tensor power of a     *)
(* polynomial tensor are polynomials). In the proof of                       *)
(* BEAL_GAUSS_CORE_PF_POLY the exponent of the extracted coefficient is a    *)
(* monomial of nu because its coefficient tensor is not zero                 *)
(* (POLY_MONOMIALS).                                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_arch.ml";;
needs "Beal/beal_gauss_coefficients.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The parameters: the tuple (V,t,w,w1,w2,q). Type variables: K the number   *)
(* field, V the type of the variables.                                       *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gparams",
 `:((K->bool)->bool)#real#(V->real)#((K->complex)->V->real)#
   ((K->complex)->V->real)#real`);;

let beal_gauss_params_v = new_definition
 `beal_gauss_params_v (d:beal_gparams) = FST d`;;

let beal_gauss_params_t = new_definition
 `beal_gauss_params_t (d:beal_gparams) = FST(SND d)`;;

let beal_gauss_params_w = new_definition
 `beal_gauss_params_w (d:beal_gparams) = FST(SND(SND d))`;;

let beal_gauss_params_w1 = new_definition
 `beal_gauss_params_w1 (d:beal_gparams) = FST(SND(SND(SND d)))`;;

let beal_gauss_params_w2 = new_definition
 `beal_gauss_params_w2 (d:beal_gparams) = FST(SND(SND(SND(SND d))))`;;

let beal_gauss_params_q = new_definition
 `beal_gauss_params_q (d:beal_gparams) = SND(SND(SND(SND(SND d))))`;;

(* The typing of V and the conditions on t and q *)
let beal_gauss_params = new_definition
 `beal_gauss_params (k:K ring) (d:beal_gparams) <=>
    FINITE (beal_gauss_params_v d) /\
    beal_gauss_params_v d SUBSET tr_arith_fin_place k /\
    &0 < beal_gauss_params_t d /\
    &0 <= beal_gauss_params_q d`;;

(* The components of an explicit tuple, and its validity                     *)
let BEAL_GAUSS_PARAMS_CLAUSES = prove
 (`(!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_v (V,t,w,w1,w2,q) = V) /\
   (!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_t (V,t,w,w1,w2,q) = t) /\
   (!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_w (V,t,w,w1,w2,q) = w) /\
   (!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_w1 (V,t,w,w1,w2,q) = w1) /\
   (!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_w2 (V,t,w,w1,w2,q) = w2) /\
   (!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_q (V,t,w,w1,w2,q) = q) /\
   (!(k:K ring) V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params k (V,t,w,w1,w2,q) <=>
        FINITE V /\ V SUBSET tr_arith_fin_place k /\ &0 < t /\ &0 <= q)`,
  REWRITE_TAC[beal_gauss_params; beal_gauss_params_v; beal_gauss_params_t;
              beal_gauss_params_w; beal_gauss_params_w1; beal_gauss_params_w2;
              beal_gauss_params_q]);;

let beal_gauss_params_radius = new_definition
 `beal_gauss_params_radius (d:beal_gparams) (sg:K->complex) (j:V) =
    (beal_gauss_params_w1 d sg j - beal_gauss_params_w d j +
     beal_gauss_params_q d *
     (beal_gauss_params_w2 d sg j - beal_gauss_params_w d j)) /
    beal_gauss_params_t d`;;

(* The radius of an explicit tuple of parameters                             *)
let BEAL_GAUSS_EXISTENCE_RADIUS = prove
 (`!V t (w:V->real) (w1:(K->complex)->V->real) w2 q.
        beal_gauss_params_radius (V,t,w,w1,w2,q) =
        \sg j. (w1 sg j - w j + q * (w2 sg j - w j)) / t`,
  REWRITE_TAC[FUN_EQ_THM; beal_gauss_params_radius;
              BEAL_GAUSS_PARAMS_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The product formula inequality for a profile, anchored at c.              *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_polynomial_formula = new_definition
 `beal_gauss_polynomial_formula (k:K ring) (S:beal_gsys) (d:beal_gparams)
                                (M:(K->complex)->real)
                                (f:beal_pmb->(V->real)->real) (c:real) <=>
    sum (beal_gauss_params_v d)
        (\v. tr_arith_place_weight k (INR v) *
             beal_gauss_system_mean S v (beal_gauss_params_t d)
               (\s. c - f (beal_gauss_system_lab S v (beal_gauss_params_t d) s)
                          (beal_gauss_params_w d))) <=
    sum (complex_embeddings k)
        (\sg. beal_gauss_params_t d * M sg +
              (f (beal_gauss_system_cold S) (beal_gauss_params_w1 d sg) - c) +
              beal_gauss_params_q d *
              (f (beal_gauss_system_cold S) (beal_gauss_params_w2 d sg) - c)) /
    &(CARD (complex_embeddings k))`;;

let beal_gauss_bounded = new_definition
 `beal_gauss_bounded (k:K ring) (S:beal_gsys)
                     (f:beal_pmb->(V->real)->real) <=>
    !v t w. v IN tr_arith_fin_place k
            ==> beal_mean_bdd (beal_gauss_system_omega S v t)
                              (\s. f (beal_gauss_system_lab S v t s) w)`;;

(* The transfer along a comparison of profiles (n is a real number) *)
let BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (d:beal_gparams) M
    (f:beal_pmb->(V->real)->real) g c b (n:real).
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\ &0 < n /\
        beal_gauss_polynomial_formula k S d (\sg. n * M sg) g b /\
        beal_gauss_bounded k S g /\ beal_gauss_bounded k S f /\
        (!p w. beal_cone_price_model p /\
               beal_cone_pm_ring p = beal_gauss_system_ring S /\
               beal_gauss_good ka (beal_gauss_system_arena S) p
               ==> g p w - b <= n * (f p w - c))
        ==> beal_gauss_polynomial_formula k S d M f c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_polynomial_formula] THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_params]) THEN
  SUBGOAL_THEN `FINITE (complex_embeddings (k:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_NUMBER_FIELD; COMPLEX_EMBEDDINGS_HAS_SIZE;
                  HAS_SIZE];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[REAL_LE_LMUL_EQ; REAL_LE_TRANS]
   `!n. &0 < n /\ n * x <= a /\ b <= n * y ==> a <= b ==> x <= y`) THEN
  EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:K->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `n * w * x:real = w * n * x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_ARITH_PLACE_WEIGHT_POS;
       BEAL_GAUSS_SYSTEM_NUMBER_FIELD; TR_ARITH_FIN_PLACE_PLACE_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `v:K->bool`;
      `beal_gauss_params_t (d:beal_gparams)`] BEAL_GAUSS_SYSTEM_MEAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP BEAL_MEAN_MUL th)]) THEN
    MATCH_MP_TAC BEAL_MEAN_MONO THEN
    EXISTS_TAC
     `beal_gauss_system_omega (S:beal_gsys) v
        (beal_gauss_params_t (d:beal_gparams))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_MEAN_BDD_SMUL THEN
      MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN ASM_SMT_TAC[BEAL_MEAN_BDD_CONST;
        beal_gauss_bounded];
      MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN ASM_SMT_TAC[BEAL_MEAN_BDD_CONST;
        beal_gauss_bounded];
      X_GEN_TAC `s:W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`beal_gauss_system_lab (S:beal_gsys) v
           (beal_gauss_params_t (d:beal_gparams)) (s:W)`;
        `beal_gauss_params_w (d:beal_gparams):V->real`]) THEN
      ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_CORE_GOOD]];
    REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; GSYM SUM_LMUL] THEN
    ASM_SMT_TAC[SUM_LE; beal_gauss_system_ring; BEAL_GAUSS_SYSTEM_COLD;
      BEAL_GAUSS_CORE_COLD_GOOD; REAL_LE_LMUL]]);;

let BEAL_GAUSS_PF_LIMIT = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (d:beal_gparams) M
    (f:beal_pmb->(V->real)->real) c (l:(I)net) R F' C.
        beal_gauss_system k ka i S /\ beal_gauss_params k d /\
        ~trivial_limit l /\
        (!sg. sg IN complex_embeddings k ==> ((\j. R j sg) ---> M sg) l) /\
        (!w. ((\j. F' j (beal_gauss_system_cold S) w) --->
              f (beal_gauss_system_cold S) w) l) /\
        (!v. v IN tr_arith_fin_place k
             ==> ((\j. beal_gauss_system_mean S v (beal_gauss_params_t d)
                         (\s. F' j (beal_gauss_system_lab S v
                                      (beal_gauss_params_t d) s)
                                   (beal_gauss_params_w d))) --->
                  beal_gauss_system_mean S v (beal_gauss_params_t d)
                    (\s. f (beal_gauss_system_lab S v
                              (beal_gauss_params_t d) s)
                           (beal_gauss_params_w d))) l) /\
        (C ---> c) l /\
        eventually
         (\j. beal_gauss_polynomial_formula k S d (R j) (F' j) (C j)) l
        ==> beal_gauss_polynomial_formula k S d M f c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_polynomial_formula] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_params]) THEN
  SUBGOAL_THEN `FINITE (complex_embeddings (k:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_NUMBER_FIELD; COMPLEX_EMBEDDINGS_HAS_SIZE;
                  HAS_SIZE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN beal_gauss_params_v (d:beal_gparams)
        ==> v IN tr_arith_fin_place (k:K ring) /\
            beal_mean (beal_gauss_system_omega (S:beal_gsys) v
                         (beal_gauss_params_t d))
                      (beal_gauss_system_mean S v (beal_gauss_params_t d))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_MEAN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if fst(dest_const(fst(strip_comb(concl th)))) = "eventually"
    then MP_TAC th else NO_TAC) THEN
  MATCH_MP_TAC(SMT[REALLIM_LE]
   `!net (f:I->real) g l m.
        ~trivial_limit net /\ (f ---> l) net /\ (g ---> m) net
        ==> eventually (\x. f x <= g x) net ==> l <= m`) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:K->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:K->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP BEAL_MEAN_SUB th; MATCH_MP BEAL_MEAN_CONST th]) THEN
    ASM_SIMP_TAC[REALLIM_LMUL; REALLIM_SUB];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REALLIM_RMUL THEN
    MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REALLIM_LMUL; REALLIM_SUB]]);;

let BEAL_GAUSS_PF_EPS = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (d:beal_gparams) M
    (f:beal_pmb->(V->real)->real) c R.
        beal_gauss_system k ka i S /\ beal_gauss_params k d /\
        (!sg. sg IN complex_embeddings k
              ==> ((\e. R e sg) ---> M sg)
                  (atreal (&0) within {e | &0 < e})) /\
        (!e. &0 < e
             ==> beal_gauss_polynomial_formula k S d (R e) f (c - e))
        ==> beal_gauss_polynomial_formula k S d M f c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `d:beal_gparams`;
    `M:(K->complex)->real`; `f:beal_pmb->(V->real)->real`; `c:real`;
    `atreal (&0) within {e | &0 < e}`;
    `R:real->(K->complex)->real`;
    `\e:real. (f:beal_pmb->(V->real)->real)`;
    `\e:real. c - e`] BEAL_GAUSS_PF_LIMIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT; REALLIM_CONST] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_SUB_RZERO] THEN
    ASM_SIMP_TAC[REALLIM_SUB; REALLIM_CONST; REALLIM_WITHINREAL_ID];
    ASM_SMT_TAC[EVENTUALLY_WITHINREAL; REAL_LT_01]]);;

(* ------------------------------------------------------------------------- *)
(* Monomial and polynomial profiles.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_system_mon_prof = new_definition
 `beal_gauss_system_mon_prof (S:beal_gsys) (L:(real^2)layout) (TT:idx->A)
                             (m:V->num) (p:beal_pmb) (w:V->real) =
    rh_flex_price_real (beal_cone_pm_price p) L
      (\x. beal_gauss_arena_emb (beal_gauss_system_arena S) (TT x)) -
    beal_gauss_wt m w`;;

let beal_gauss_system_poly_prof = new_definition
 `beal_gauss_system_poly_prof (ka:A ring) (nu:V->bool) (S:beal_gsys)
                              (L:(real^2)layout) (P:idx->(V->num)->A)
                              (p:beal_pmb) (w:V->real) =
    beal_gauss_poly ka nu (beal_gauss_system_arena S) p L P w`;;

(* ------------------------------------------------------------------------- *)
(* The product formula for monomial and polynomial profiles.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_CORE_BDD_REAL = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) L U v t.
        beal_gauss_core k ka i S /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier (beal_gauss_system_ring S)) /\
        v IN tr_arith_fin_place k
        ==> beal_mean_bdd (beal_gauss_system_omega S v t)
              (\s. rh_flex_price_real
                     (beal_cone_pm_price (beal_gauss_system_lab S v t s)) L U)`,
  ASM_SMT_TAC[BEAL_GAUSS_CORE_REGULAR; BEAL_MEAN_BDD_OF_CONTINUOUS]);;

let BEAL_GAUSS_CORE_BOUNDED_MON = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) L TT (m:V->num).
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier ka)
        ==> beal_gauss_bounded k S (beal_gauss_system_mon_prof S L TT m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_bounded; beal_gauss_system_mon_prof] THEN
  ASM_SMT_TAC[BEAL_MEAN_BDD_SUB; BEAL_MEAN_BDD_CONST; BEAL_GAUSS_CORE_BDD_REAL;
    BEAL_GAUSS_SYSTEM_ARENA; beal_gauss_arena; RING_HOMOMORPHISM_IN_CARRIER]);;

let BEAL_GAUSS_CORE_BOUNDED_POLY = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (nu:V->bool) L P.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\ FINITE nu /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu))
        ==> beal_gauss_bounded k S (beal_gauss_system_poly_prof ka nu S L P)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_bounded; beal_gauss_system_poly_prof;
              beal_gauss_poly] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_MEAN_BDD_CONGR THEN
  EXISTS_TAC
   `\s:W. rh_flex_price_real
            (beal_cone_pm_price (beal_gauss_system_lab (S:beal_gsys) v t s)) L
            (\x. beal_gauss_arena_eval ka (beal_gauss_system_ring S) nu
                   (beal_gauss_system_arena S) w
                   ((P:idx->(V->num)->A) x))` THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SYSTEM_LAB; BEAL_GAUSS_CORE_BDD_REAL;
    beal_gauss_arena_eval; POLY_EXTEND]);;

(* The weight of an exponent at the radius (for BEAL_GAUSS_CORE_PF_MON) *)
let BEAL_GAUSS_POLYNOMIAL_FORMULA_WT_RADIUS = prove
 (`!(d:beal_gparams) (m:V->num) sg.
        FINITE (monomial_vars m) /\ &0 < beal_gauss_params_t d
        ==> beal_gauss_params_t d *
            beal_gauss_wt m (beal_gauss_params_radius d sg) =
            (beal_gauss_wt m (beal_gauss_params_w1 d sg) -
             beal_gauss_wt m (beal_gauss_params_w d)) +
            beal_gauss_params_q d *
            (beal_gauss_wt m (beal_gauss_params_w2 d sg) -
             beal_gauss_wt m (beal_gauss_params_w d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_gauss_wt; GSYM SUM_SUB; GSYM SUM_LMUL;
    GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:V` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_gauss_params_radius] THEN
  UNDISCH_TAC `&0 < beal_gauss_params_t (d:beal_gparams)` THEN
  CONV_TAC REAL_FIELD);;

(* The product formula of the core, for the price of an integral constant    *)
(* tensor minus the weight of an exponent                                    *)
let BEAL_GAUSS_CORE_PF_MON = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) (d:beal_gparams) M L TT
    (m:V->num).
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\ FINITE (monomial_vars m) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x)) /\
        beal_gauss_arch k ka (tr_tensor_layout_fmt L) i TT
          (\sg. M sg - beal_gauss_wt m (beal_gauss_params_radius d sg))
        ==> beal_gauss_polynomial_formula k S d M
              (beal_gauss_system_mon_prof S L TT m)
              (beal_gauss_system_mon_prof S L TT m
                 (beal_gauss_system_cold S) (beal_gauss_params_w d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_params]) THEN
  REWRITE_TAC[beal_gauss_polynomial_formula; beal_gauss_system_mon_prof;
    REAL_ARITH `(a - x) - (b - x):real = a - b`] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `L:(real^2)layout`;
    `TT:idx->A`;
    `\sg:K->complex.
        M sg - beal_gauss_wt (m:V->num)
                 (beal_gauss_params_radius (d:beal_gparams) sg)`;
    `beal_gauss_params_v (d:beal_gparams)`;
    `beal_gauss_params_t (d:beal_gparams)`] BEAL_GAUSS_CORE_PF) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `c = c' ==> x <= c ==> x <= c'`) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC; GSYM SUM_LMUL] THEN
  ASM_SMT_TAC[SUM_EQ; BEAL_GAUSS_POLYNOMIAL_FORMULA_WT_RADIUS]);;

(* A tensor power of a polynomial tensor has its values in the polynomial    *)
(* ring (a ring product)                                                     *)
let BEAL_GAUSS_POLYNOMIAL_FORMULA_TPOW = prove
 (`!(ka:A ring) (nu:V->bool) P n x.
        tr_tensor_tpow (poly_ring ka nu) P n x IN
        ring_carrier (poly_ring ka nu)`,
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi; RING_PRODUCT]);;

(* The product formula for the price of an integral polynomial tensor with   *)
(* an archimedean bound on the torus of the radii                            *)
let BEAL_GAUSS_CORE_PF_POLY = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) d M (nu:idx->bool) L P.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\ FINITE nu /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu) /\
        beal_gauss_poly_arch k ka nu (tr_tensor_layout_fmt L) i P
          (beal_gauss_params_radius d) M
        ==> beal_gauss_polynomial_formula k S d M
              (beal_gauss_system_poly_prof ka nu S L P)
              (beal_gauss_system_poly_prof ka nu S L P
                 (beal_gauss_system_cold S) (beal_gauss_params_w d))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_GAUSS_PF_EPS THEN
  MAP_EVERY EXISTS_TAC
   [`ka:A ring`; `i:K->A`; `\e:real. (M:(K->complex)->real)`] THEN
  ASM_REWRITE_TAC[REALLIM_CONST] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (ka:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_BASE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_INT_POLY_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_COLD) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_gauss_system_ring] o
    MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_CORE_COLD_GOOD) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `beal_gauss_system_arena (S:beal_gsys)`;
    `beal_gauss_system_cold (S:beal_gsys)`; `L:(real^2)layout`;
    `P:idx->(idx->num)->A`;
    `beal_gauss_params_w
       (d:((K->bool)->bool)#real#(idx->real)#((K->complex)->idx->real)#
          ((K->complex)->idx->real)#real)`;
    `e / &2`] BEAL_GAUSS_GOOD_EXTRACT) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:idx->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ext")))) THEN
  ABBREV_TAC
   `TT = beal_gauss_coeff
           (tr_tensor_tpow (poly_ring (ka:A ring) (nu:idx->bool)) P n)
           (m:idx->num)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_POWER_COEFF_POS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_GAUSS_POWER_COEFF_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `monomial (nu:idx->bool) (m:idx->num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_gauss_coeff; POLY_MONOMIALS;
     BEAL_GAUSS_POLYNOMIAL_FORMULA_TPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pow (L:(real^2)layout) n)
        ==> integral_element (integer_ring,ka) (ring_of_int ka)
                             ((TT:idx->A) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN EXPAND_TAC "TT" THEN
    ASM_SMT_TAC[BEAL_GAUSS_INT_COEFF_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`ka:A ring`; `i:K->A`;
    `beal_gauss_system_mon_prof (S:beal_gsys)
       (tr_tensor_layout_pow (L:(real^2)layout) n) (TT:idx->A) (m:idx->num)`;
    `beal_gauss_system_mon_prof (S:beal_gsys)
       (tr_tensor_layout_pow (L:(real^2)layout) n) (TT:idx->A) (m:idx->num)
       (beal_gauss_system_cold S)
       (beal_gauss_params_w
         (d:((K->bool)->bool)#real#(idx->real)#((K->complex)->idx->real)#
          ((K->complex)->idx->real)#real))`;
    `&n:real`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_GAUSS_CORE_PF_MON THEN
    MAP_EVERY EXISTS_TAC [`ka:A ring`; `i:K->A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[monomial]; ALL_TAC] THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_REL_POW] THEN EXPAND_TAC "TT" THEN
    MATCH_MP_TAC BEAL_GAUSS_POLY_ARCH_CAUCHY THEN
    EXISTS_TAC `nu:idx->bool` THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_TENSOR_LAYOUT_FINITE;
      BEAL_GAUSS_POLYNOMIAL_FORMULA_TPOW; ETA_AX; BEAL_GAUSS_POLY_ARCH_POW];
    ASM_SMT_TAC[BEAL_GAUSS_CORE_BOUNDED_MON; INTEGRAL_ELEMENT_IN_CARRIER];
    ASM_SIMP_TAC[BEAL_GAUSS_CORE_BOUNDED_POLY];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[beal_gauss_system_mon_prof; beal_gauss_system_poly_prof] THEN
    MP_TAC(ISPECL
     [`ka:A ring`; `nu:idx->bool`; `L:(real^2)layout`;
      `P:idx->(idx->num)->A`; `e / &2`; `n:num`; `m:idx->num`;
      `beal_gauss_system_arena (S:beal_gsys)`; `p:beal_pmb`; `w:idx->real`]
     BEAL_GAUSS_POWER_COEFF_LE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_ARENA];
      ALL_TAC] THEN
    REMOVE_THEN "ext" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

type_invention_error := false;;
