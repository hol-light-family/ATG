(* ========================================================================= *)
(* The auxiliary bands and rows for a discount d: a family of m bands that   *)
(* covers a period (the powers of a prime p), each with a basis of           *)
(* admissible rows; their existence for every discount slightly below the    *)
(* width of the band of the input.                                           *)
(*                                                                           *)
(*   :beal_ns_aux                the pairs (D,chi), of the type              *)
(*                               (num->beal_band)#                           *)
(*                               (num->(complex#complex)#(complex#complex))  *)
(*   beal_ns_aux k s ph S d p m a   the validity of the pair a               *)
(*   beal_ns_aux_d a, beal_ns_aux_chi a   the components D, chi              *)
(*   BEAL_NS_AUX_CLAUSES, _AUX_TUPLE   the components and the validity of    *)
(*                               an explicit pair                            *)
(*   BEAL_NS_AUX_COVER, _AUX_BASIS, _AUX_ADMITS   the three conditions of    *)
(*                               the validity                                *)
(*   BEAL_NS_AUXILIARY           the existence                               *)
(*                                                                           *)
(* Encoding (see Beal/beal_neutral_substitution_local_boxes.ml and           *)
(* Beal/beal_neutral_substitution_coercive.ml for the input, ph, S,          *)
(* beal_ns_admits and the bases).                                            *)
(* - beal_ns_aux is a tuple with a validity predicate. D:num->beal_band is   *)
(*   used at i < m; chi i is the pair of the two rows of a basis, FST(chi i) *)
(*   and SND(chi i), and the basis property is the nonvanishing of the       *)
(*   determinant                                                             *)
(*   FST(FST(chi i)) * SND(SND(chi i)) - SND(FST(chi i)) * FST(SND(chi i))   *)
(*   (complex arithmetic; the entries lie in k by the typing inside          *)
(*   beal_ns_admits). The conjuncts of the predicate: the covering, at the   *)
(*   index set {i | i < m}; for i < m the basis property and that the two    *)
(*   rows are admissible. The tuple is not normalized: D and chi are only    *)
(*   applied at i < m.                                                       *)
(* - The prime p is p:num; prime p is a conjunct of the statement of         *)
(*   BEAL_NS_AUXILIARY, not of the predicate.                                *)
(* - For every d slightly below the width w is written                       *)
(*   eventually (\d. ..) (atreal w within {d | d < w}).                      *)
(* Inputs: Beal/beal_neutral_substitution_periods.ml (beal_ns_covers,        *)
(* BEAL_NS_COVERING), Beal/beal_neutral_substitution_coercive.ml             *)
(* (beal_ns_has_basis, BEAL_NS_HAS_BASIS_OFTEN; with it                      *)
(* Beal/beal_neutral_substitution_local_boxes.ml: beal_ns_admits).           *)
(* Proof of BEAL_NS_AUXILIARY: BEAL_NS_HAS_BASIS_OFTEN gives g, N and the    *)
(* offsets; BEAL_NS_COVERING at A = \t. beal_ns_has_basis k s ph S d         *)
(* (beal_ns_log_band g t) gives C, p, m and the points t i; z = inv(exp g);  *)
(* the rows by choice from beal_ns_has_basis; B <= exp(t i) from             *)
(* B <= t i <= exp(t i) (REAL_EXP_LE_X).                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_neutral_substitution_periods.ml";;
needs "Beal/beal_neutral_substitution_coercive.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary bands and rows for discount d, covering a period: the pair      *)
(* (D,chi).                                                                  *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_ns_aux",
 `:(num->beal_band)#(num->(complex#complex)#(complex#complex))`);;

let beal_ns_aux_d = new_definition
 `beal_ns_aux_d (a:beal_ns_aux) = FST a`;;

(* chi i is the pair of the two rows *)
let beal_ns_aux_chi = new_definition
 `beal_ns_aux_chi (a:beal_ns_aux) = SND a`;;

(* The validity. The conjuncts: the covering; for i < m, chi i is a basis of *)
(* K^2 and both its rows are admissible on D i.                              *)
let beal_ns_aux = new_definition
 `beal_ns_aux (k:complex ring) (s:beal_input)
              (ph:(complex->bool)->complex->complex)
              (S:(complex->bool)->bool) (d:real) (p:num) (m:num)
              (a:beal_ns_aux) <=>
    beal_ns_covers p {i:num | i < m} (beal_ns_aux_d a) /\
    (!i. i < m
         ==> ~(FST(FST(beal_ns_aux_chi a i)) * SND(SND(beal_ns_aux_chi a i)) -
               SND(FST(beal_ns_aux_chi a i)) * FST(SND(beal_ns_aux_chi a i)) =
               Cx(&0)) /\
             beal_ns_admits k s ph S d (beal_ns_aux_d a i)
                            (FST(beal_ns_aux_chi a i)) /\
             beal_ns_admits k s ph S d (beal_ns_aux_d a i)
                            (SND(beal_ns_aux_chi a i)))`;;

(* The components of an explicit tuple *)
let BEAL_NS_AUX_CLAUSES = prove
 (`!D (chi:num->(complex#complex)#(complex#complex)).
        beal_ns_aux_d (D,chi) = D /\ beal_ns_aux_chi (D,chi) = chi`,
  REWRITE_TAC[beal_ns_aux_d; beal_ns_aux_chi]);;

(* The validity of an explicit tuple *)
let BEAL_NS_AUX_TUPLE = prove
 (`!k s ph S d p m D chi.
        beal_ns_aux k s ph S d p m (D,chi) <=>
        beal_ns_covers p {i:num | i < m} D /\
        (!i. i < m
             ==> ~(FST(FST(chi i)) * SND(SND(chi i)) -
                   SND(FST(chi i)) * FST(SND(chi i)) = Cx(&0)) /\
                 beal_ns_admits k s ph S d (D i) (FST(chi i)) /\
                 beal_ns_admits k s ph S d (D i) (SND(chi i)))`,
  REWRITE_TAC[beal_ns_aux; BEAL_NS_AUX_CLAUSES]);;

let BEAL_NS_AUX_COVER = prove
 (`!k s ph S d p m a.
        beal_ns_aux k s ph S d p m a
        ==> beal_ns_covers p {i:num | i < m} (beal_ns_aux_d a)`,
  SIMP_TAC[beal_ns_aux]);;

(* chi i is a basis of K^2 *)
let BEAL_NS_AUX_BASIS = prove
 (`!k s ph S d p m a i.
        beal_ns_aux k s ph S d p m a /\ i < m
        ==> ~(FST(FST(beal_ns_aux_chi a i)) * SND(SND(beal_ns_aux_chi a i)) -
              SND(FST(beal_ns_aux_chi a i)) * FST(SND(beal_ns_aux_chi a i)) =
              Cx(&0))`,
  SIMP_TAC[beal_ns_aux]);;

(* Both rows of chi i are admissible on D i *)
let BEAL_NS_AUX_ADMITS = prove
 (`!k s ph S d p m a i.
        beal_ns_aux k s ph S d p m a /\ i < m
        ==> beal_ns_admits k s ph S d (beal_ns_aux_d a i)
                           (FST(beal_ns_aux_chi a i)) /\
            beal_ns_admits k s ph S d (beal_ns_aux_d a i)
                           (SND(beal_ns_aux_chi a i))`,
  SIMP_TAC[beal_ns_aux]);;

(* ------------------------------------------------------------------------- *)
(* The existence of auxiliary bands and rows.                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_AUXILIARY = prove
 (`!k emb s ph S.
          beal_spectral_field k /\ beal_spectral_input k emb s /\
          (!v. v IN tr_arith_fin_place k
               ==> ph v IN
                   group_carrier(galois_group (subfield_generated k {},k) I)) /\
          FINITE S /\ S SUBSET tr_arith_fin_place k /\
          (!v. v IN tr_arith_fin_place k /\ ~(v IN S)
               ==> beal_spectral_flag_w (beal_spectral_input_flag s v) = &0)
          ==> eventually
               (\d. ?z C.
                      &0 < C /\
                      !R. ?p. prime p /\ R <= log(&p) /\
                              ?m:num.
                                &m <= C * log(&p) /\
                                !B. ?a. beal_ns_aux k s ph S d p m a /\
                                        (!i. i < m
                                             ==> B <= beal_band_lo
                                                        (beal_ns_aux_d a i)) /\
                                        (!i. i < m
                                             ==> beal_band_lo
                                                   (beal_ns_aux_d a i) /
                                                 beal_band_hi
                                                   (beal_ns_aux_d a i) = z))
               (atreal (beal_band_width (beal_spectral_input_band s)) within
                {d | d < beal_band_width (beal_spectral_input_band s)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_NS_HAS_BASIS_OFTEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `d:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `offset:num->real` ASSUME_TAC)))) THEN
  MP_TAC(BETA_RULE(SPECL
   [`N:num`; `offset:num->real`; `g:real`;
    `\t. beal_ns_has_basis k s ph S d (beal_ns_log_band g t)`]
    BEAL_NS_COVERING)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "cov"))) THEN
  MAP_EVERY EXISTS_TAC [`inv(exp g)`; `C:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `R:real` THEN
  REMOVE_THEN "cov" (MP_TAC o SPEC `R:real`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `B:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `B:real`) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?chi:num->(complex#complex)#(complex#complex).
        !i. i < m
            ==> ~(FST(FST(chi i)) * SND(SND(chi i)) -
                  SND(FST(chi i)) * FST(SND(chi i)) = Cx(&0)) /\
                beal_ns_admits k s ph S d (beal_ns_log_band g (t i))
                               (FST(chi i)) /\
                beal_ns_admits k s ph S d (beal_ns_log_band g (t i))
                               (SND(chi i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[beal_ns_has_basis] THEN
    ASM_SMT_TAC[EXISTS_PAIR_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `((\i:num. beal_ns_log_band g (t i)),
     (chi:num->(complex#complex)#(complex#complex)))` THEN
  ASM_SIMP_TAC[BEAL_NS_AUX_TUPLE; BEAL_NS_AUX_CLAUSES; BEAL_NS_LOG_BAND] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `g:real` REAL_EXP_POS_LT) THEN
    MP_TAC(SPEC `(t:num->real) i` REAL_EXP_POS_LT) THEN
    CONV_TAC REAL_FIELD]);;

type_invention_error := false;;
