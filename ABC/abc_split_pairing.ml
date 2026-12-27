(* ========================================================================= *)
(* The coefficient pairing identity (section 4.4 of the abc paper). Pairing  *)
(* an ordinary polynomial, through its coefficients, with probe rows gives   *)
(* the coefficients after translation and multiplication                     *)
(* (ABC_SPLIT_PAIRING_COEFF); normalization to any monomial of degree at     *)
(* most J on the target product jet (abc_split_normalizes), for a factor     *)
(* independent of the ordinary variables by a jet inverse                    *)
(* (ABC_SPLIT_NORMALIZES_WITT); and the coefficient pairing construction of  *)
(* a polynomial certificate (ABC_SPLIT_HAS_CERT_PAIRING).                    *)
(*                                                                           *)
(*   abc_split_normalizes p s r vs z d J x Omega                             *)
(*                         the normalization of Omega to every monomial of   *)
(*                         degree at most J on the product jet at z          *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_split_core.ml, ABC/abc_split_encode.ml,  *)
(* Tensor/tr_shared_poly_action_defs.ml and ABC/abc_certificate.ml).         *)
(* - The variables are a FINITE set vs:V->bool (ABC_SPLIT_NORMALIZES_WITT    *)
(*   does not need finiteness); the monomials of degree at most d are        *)
(*   tr_poly_action_mon vs d (multi-indices with support in vs and degree at *)
(*   most d). The polynomials are typed: polynomials over a ring a are in    *)
(*   poly_ring a vs, Witt polynomials in the polynomial ring of the slots    *)
(*   (i,j) with i IN vs and j < s, mixed polynomials in                      *)
(*   abc_split_mixed_on r s vs (hypotheses).                                 *)
(* - ABC_SPLIT_PAIRING_COEFF: the tags are a FINITE set tau:T->bool with     *)
(*   the degree bounds Lt:T->num; the pairs are the (t,n) with t IN tau and  *)
(*   n IN tr_poly_action_mon vs (Lt t); S is S:T#(V->num)->A; the            *)
(*   translation by z and the monomial of n are                              *)
(*   tr_mv_polynomial_translate a z and                                      *)
(*   tr_mv_polynomial_monomial a n (ring_1 a); the coefficient ring is       *)
(*   a:A ring.                                                               *)
(* - abc_split_normalizes: the monomials m range over                        *)
(*   tr_poly_action_mon vs J; the witness U is a mixed polynomial, typed in  *)
(*   abc_split_mixed_on r s vs; the monomial of m among the mixed            *)
(*   polynomials is                                                          *)
(*   tr_mv_polynomial_monomial (abc_witt_wp r s) m (poly_1 r).               *)
(* - ABC_SPLIT_NORMALIZES_WITT: the factor and its jet inverse are the Witt  *)
(*   polynomials Phi, Ainv (typed over vs); x has values in ring_carrier r;  *)
(*   z is typed everywhere (!i. z i IN ring_carrier(abc_witt_w p s r)), as   *)
(*   for the jet rules.                                                      *)
(* - ABC_SPLIT_HAS_CERT_PAIRING: the labels and the alternatives are sets    *)
(*   labs:I->bool, alts:L->bool of types I, L (as in                         *)
(*   ABC/abc_certificate.ml); the probes are                                 *)
(*   probe:I->L->T#(V->num)->(V->num)->A, the certificate has rows the pairs *)
(*   above and columns tr_poly_action_mon vs J: it is                        *)
(*   abc_has_cert r p s vs labs alts rows cols. The families x, R, B, Omega  *)
(*   are typed (values in ring_carrier r, in abc_split_mixed_on r s vs) on   *)
(*   the labels, alternatives and tags; first IN alts and target IN labs;    *)
(*   the quantifiers of the hypotheses range over these sets; the entries of *)
(*   the probes are taken as constants by poly_const r; the sum over tau is  *)
(*   ring_sum (abc_split_mixed r s) tau.                                     *)
(* - The hypotheses: field r; prime p /\ ~(p = 2) (the prime 2 is excluded   *)
(*   in ABC/abc_witt_vec.ml).                                                *)
(* - Proofs: ABC_SPLIT_PAIRING_COEFF is proved for one tag in                *)
(*   ABC_SPLIT_PAIRING_T_LEMMA, which expands B t in its coefficient vector  *)
(*   (TR_POLY_ACTION_FROM_COEFFS_COEFF_VEC) and moves the translation and    *)
(*   the product through the sum; ABC_SPLIT_HAS_CERT_PAIRING takes for       *)
(*   G m (t,n) the coefficient at n of the product of B t and Vm m, with     *)
(*   Vm m the witness of the normalization at m, and derives every entry of  *)
(*   the product of G and the probe from ABC_SPLIT_PAIRING_COEFF. Further    *)
(*   internal lemmas: ABC_SPLIT_PAIRING_POLY_MUL_LEMMA,                      *)
(*   _PAIRING_MONOMIAL_LEMMA,                                                *)
(*   _PAIRING_WP_OPS_LEMMA, _MIXED_ON_POLY_LEMMA, _MIXED_ON_MUL_LEMMA,       *)
(*   _PAIRING_RMATRIX_MUL_IN_LEMMA (the entries of a matrix product lie in   *)
(*   the ring). The membership side conditions of ABC_SPLIT_NORMALIZES_WITT  *)
(*   and ABC_SPLIT_HAS_CERT_PAIRING are discharged with the lemmas           *)
(*   ABC_SPLIT_MIXED_CARRIER_LEMMA, _OPS_LEMMA, _ON_HOM_LEMMA and            *)
(*   _DEG_MUL_LEMMA of ABC/abc_split_core.ml.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_certificate.ml";;
needs "ABC/abc_split_rect.ml";;
needs "Tensor/tr_poly_action_coords.ml";;
needs "Tensor/tr_poly_action_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The combinatorial identity of the pairing.                                *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_PAIRING_POLY_MUL_LEMMA = prove
 (`!(r:A ring) (s:V->bool) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_mul r p q IN ring_carrier(poly_ring r s)`,
  ASM_SMT_TAC[RING_MUL; POLY_RING_CLAUSES]);;

let ABC_SPLIT_PAIRING_MONOMIAL_LEMMA = prove
 (`!(a:A ring) (n:V->num) c.
        c IN ring_carrier a /\ FINITE(monomial_vars n)
        ==> tr_mv_polynomial_monomial a n c =
            poly_mul a (poly_const a c)
              (tr_mv_polynomial_monomial a n (ring_1 a))`,
  ASM_SMT_TAC[POLY_MUL_CONST; RING_POLYNOMIAL;
    TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1; FUN_EQ_THM;
    tr_mv_polynomial_monomial; RING_MUL_RID; RING_MUL_RZERO]);;

let ABC_SPLIT_PAIRING_T_LEMMA = prove
 (`!(a:A ring) (vs:V->bool) (z:V->A) Rt Bt L (J:V->num).
        FINITE vs /\ (!i. z i IN ring_carrier a) /\
        Rt IN ring_carrier(poly_ring a vs) /\
        Bt IN ring_carrier(poly_ring a vs) /\ poly_deg a Bt <= L
        ==> poly_mul a Rt (tr_mv_polynomial_translate a z Bt) J =
            ring_sum a (tr_poly_action_mon vs L)
              (\n. ring_mul a (Bt n)
                     (poly_mul a Rt
                        (tr_mv_polynomial_translate a z
                           (tr_mv_polynomial_monomial a n (ring_1 a))) J))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(tr_poly_action_mon (vs:V->bool) L)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_POLY_ACTION_MON_FINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `vs:V->bool`; `z:V->A`]
                TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[CONJUNCT2 POLY_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUM th) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE
      [ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th))) THEN
  SUBGOAL_THEN
   `!n. n IN tr_poly_action_mon (vs:V->bool) L
        ==> FINITE(monomial_vars n) /\ (Bt:(V->num)->A) n IN ring_carrier a /\
            tr_mv_polynomial_monomial a n (ring_1 a) IN
            ring_carrier(poly_ring a vs) /\
            tr_mv_polynomial_monomial a n (Bt n) IN
            ring_carrier(poly_ring a vs)`
  (LABEL_TAC "nfacts") THENL
   [ASM_SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial;
      POLY_MONOMIAL_IN_CARRIER; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `vs:V->bool`; `L:num`; `Bt:(V->num)->A`]
                TR_POLY_ACTION_FROM_COEFFS_APPLY) THEN
  ASM_SIMP_TAC[TR_POLY_ACTION_FROM_COEFFS_COEFF_VEC] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
     (REWRITE_RULE[CONJUNCT2 POLY_RING_CLAUSES]
       (ISPEC `poly_ring (a:A ring) (vs:V->bool)` RING_SUM_LMUL)) o
    rator o lhand o snd) THEN
  ASM_SIMP_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    lhand o snd) THEN
  ASM_SIMP_TAC[ABC_SPLIT_PAIRING_POLY_MUL_LEMMA] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:V->num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  REMOVE_THEN "nfacts" (fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[ABC_SPLIT_PAIRING_MONOMIAL_LEMMA; POLY_CONST;
               TR_MV_POLYNOMIAL_TRANSLATE_C] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (REWRITE_RULE[CONJUNCT2 POLY_RING_CLAUSES]
       (ISPEC `poly_ring (a:A ring) (vs:V->bool)` TR_MV_HASSE_RING_LEMMA)) o
    rator o lhand o snd) THEN
  ASM_SMT_TAC[POLY_CONST; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY;
    ABC_SPLIT_PAIRING_POLY_MUL_LEMMA]);;

let ABC_SPLIT_PAIRING_COEFF = prove
 (`!(a:A ring) (vs:V->bool) (tau:T->bool) (Lt:T->num) (z:V->A) R B
    (J:V->num) (S:T#(V->num)->A).
        FINITE vs /\ FINITE tau /\ (!i. z i IN ring_carrier a) /\
        (!t. t IN tau
             ==> R t IN ring_carrier(poly_ring a vs) /\
                 B t IN ring_carrier(poly_ring a vs) /\
                 poly_deg a (B t) <= Lt t) /\
        (!t n. t IN tau /\ n IN tr_poly_action_mon vs (Lt t)
               ==> S(t,n) =
                   poly_mul a (R t)
                     (tr_mv_polynomial_translate a z
                        (tr_mv_polynomial_monomial a n (ring_1 a))) J)
        ==> ring_sum a {(t,n) | t IN tau /\ n IN tr_poly_action_mon vs (Lt t)}
              (\(t,n). ring_mul a (B t n) (S(t,n))) =
            ring_sum (poly_ring a (:V)) tau
              (\t. poly_mul a (R t) (tr_mv_polynomial_translate a z (B t))) J`,
  MAP_EVERY X_GEN_TAC
   [`a:A ring`; `vs:V->bool`; `tt:T->bool`; `Lt:T->num`; `z:V->A`;
    `R:T->(V->num)->A`; `B:T->(V->num)->A`; `J:V->num`;
    `S:T#(V->num)->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q:(V->num)->A. q IN ring_carrier(poly_ring a vs)
                    ==> q IN ring_carrier(poly_ring a (:V))`
  ASSUME_TAC THENL [MESON_TAC[POLY_RING_MONO; SUBSET_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(:V)`; `z:V->A`]
                TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!t. t IN tt
        ==> (R:T->(V->num)->A) t IN ring_carrier(poly_ring a (:V)) /\
            tr_mv_polynomial_translate a z ((B:T->(V->num)->A) t) IN
            ring_carrier(poly_ring a (:V))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_MV_POLYNOMIAL_COEFF_SUM_APPLY;
               ABC_SPLIT_PAIRING_POLY_MUL_LEMMA] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUM_PRODUCT o lhand o snd) THEN
  ASM_SIMP_TAC[TR_POLY_ACTION_MON_FINITE] THEN ANTS_TAC THENL
   [REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN EXISTS_TAC `(:V)` THEN
    ASM_SIMP_TAC[ABC_SPLIT_PAIRING_POLY_MUL_LEMMA; RING_1; SUBSET_UNIV;
                 TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:T` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `vs:V->bool`; `z:V->A`;
                 `(R:T->(V->num)->A) t`; `(B:T->(V->num)->A) t`;
                 `(Lt:T->num) t`; `J:V->num`] ABC_SPLIT_PAIRING_T_LEMMA) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Normalization on the target product jet.                                  *)
(* ------------------------------------------------------------------------- *)

let abc_split_normalizes = new_definition
 `abc_split_normalizes (p:num) (s:num) (r:A ring) (vs:V->bool)
                       (z:V->num->A) (d:real) (J:num) (x:V->A)
                       (Omega:(V->num)->(V#num->num)->A) <=>
    !m. m IN tr_poly_action_mon vs J
        ==> ?U. U IN ring_carrier(abc_split_mixed_on r s vs) /\
                abc_split_witt_deg r p d U /\
                poly_deg (abc_witt_wp r s) U <= J /\
                abc_split_rect p s r z d J
                  (poly_mul (abc_witt_wp r s) Omega
                     (abc_split_ord_shift r s x U))
                  (tr_mv_polynomial_monomial (abc_witt_wp r s) m (poly_1 r))`;;

let ABC_SPLIT_PAIRING_WP_OPS_LEMMA = prove
 (`!(r:A ring) s.
        ring_0(abc_witt_wp r s) = (poly_0 r:(V#num->num)->A) /\
        ring_1(abc_witt_wp r s) = (poly_1 r:(V#num->num)->A) /\
        ring_sub(abc_witt_wp r s) = (poly_sub r:((V#num->num)->A)->
                                     ((V#num->num)->A)->(V#num->num)->A) /\
        ring_mul(abc_witt_wp r s) = (poly_mul r:((V#num->num)->A)->
                                     ((V#num->num)->A)->(V#num->num)->A)`,
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_SPLIT_MIXED_ON_MUL_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool) f g.
        f IN ring_carrier(abc_split_mixed_on r s vs) /\
        g IN ring_carrier(abc_split_mixed_on r s vs)
        ==> poly_mul (abc_witt_wp r s) f g IN
            ring_carrier(abc_split_mixed_on r s vs)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ABC_SPLIT_MIXED_ON_HOM_LEMMA; I_THM;
    ABC_SPLIT_MIXED_OPS_LEMMA; RING_MUL]);;

let ABC_SPLIT_NORMALIZES_WITT = prove
 (`!p s (r:A ring) (vs:V->bool) (z:V->num->A) d J Phi Ainv x.
        field r /\ prime p /\ ~(p = 2) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        Phi IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        Ainv IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        (!i. x i IN ring_carrier r) /\
        abc_witt_deg r (abc_witt_wt p) d Ainv /\
        abc_witt_jet p s r z d (poly_mul r Phi Ainv) (poly_1 r)
        ==> abc_split_normalizes p s r vs z d J x
              (poly_const (abc_witt_wp r s) Phi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_normalizes] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  ABBREV_TAC `M0 = tr_mv_polynomial_monomial (r:A ring) (m:V->num) (ring_1 r)`
    THEN
  ABBREV_TAC
   `Q = tr_mv_polynomial_translate (r:A ring) (\i:V. ring_neg r (x i))
          (M0:(V->num)->A)` THEN
  EXISTS_TAC
   `poly_mul (abc_witt_wp r s)
      (poly_const (abc_witt_wp r s) (Ainv:(V#num->num)->A))
      (abc_split_ordinary (r:A ring) (Q:(V->num)->A))` THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_CARRIER_LEMMA) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(monomial_vars(m:V->num)) /\ monomial_vars m SUBSET vs /\
    monomial_deg m <= J`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:V->num) IN tr_poly_action_mon vs J` THEN
    SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M0:(V->num)->A) IN ring_carrier(poly_ring r vs)` ASSUME_TAC
    THENL
   [EXPAND_TAC "M0" THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q:(V->num)->A) IN ring_carrier(poly_ring r vs)` ASSUME_TAC
    THENL
   [EXPAND_TAC "Q" THEN
    MP_TAC(ISPECL [`r:A ring`; `vs:V->bool`; `\i:V. ring_neg r ((x:V->A) i)`]
                  TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_NEG; ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r (Q:(V->num)->A) /\ ring_polynomial r (M0:(V->num)->A) /\
    (poly_1 r:(V#num->num)->A) IN ring_carrier(abc_witt_wp r s) /\
    poly_mul r (Phi:(V#num->num)->A) Ainv IN ring_carrier(abc_witt_wp r s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring` RING_MUL) THEN
    MP_TAC(ISPEC `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring` RING_1) THEN
    ASM_SIMP_TAC[ABC_SPLIT_PAIRING_WP_OPS_LEMMA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_SPLIT_MIXED_ON_MUL_LEMMA] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [REAL_ARITH `d = d + &0`] THEN
    ASM_SIMP_TAC[ABC_SPLIT_WITT_DEG_MUL; ABC_SPLIT_WITT_DEG_ORDINARY;
                 ABC_SPLIT_WITT_DEG_C];
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `0 + poly_deg (r:A ring) (Q:(V->num)->A)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_SPLIT_MIXED_DEG_MUL_LEMMA; POLY_DEG_CONST; LE_REFL;
                   ABC_SPLIT_TOTAL_DEGREE_ORDINARY];
      REWRITE_TAC[ADD_CLAUSES]] THEN
    ASM_SMT_TAC[LE_TRANS; TR_MV_POLYNOMIAL_TOTAL_DEGREE_TRANSLATE_LE; RING_NEG;
      POLY_DEG_LE; tr_mv_polynomial_monomial];
    MP_TAC(SPEC_ALL ABC_SPLIT_ORD_SHIFT_HOM_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[ABC_SPLIT_MIXED_OPS_LEMMA;
                   MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[GSYM ABC_SPLIT_MIXED_OPS_LEMMA; ABC_SPLIT_ORD_SHIFT_C;
      GSYM ABC_SPLIT_ORDINARY_TRANSLATE] THEN
    SUBGOAL_THEN `tr_mv_polynomial_translate (r:A ring) (x:V->A) Q = M0`
    SUBST1_TAC THENL
     [EXPAND_TAC "Q" THEN
      ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_TRANSLATE; RING_NEG; RING_ADD_RNEG;
        TR_MV_POLYNOMIAL_TRANSLATE_ZERO];
      ALL_TAC] THEN
    EXPAND_TAC "M0" THEN
    REWRITE_TAC[ABC_SPLIT_ORDINARY_MONOMIAL; GSYM poly_1] THEN
    ABBREV_TAC
     `Mon = tr_mv_polynomial_monomial (abc_witt_wp r s) (m:V->num)
              (poly_1 (r:A ring):(V#num->num)->A)` THEN
    SUBGOAL_THEN
     `(Mon:(V->num)->(V#num->num)->A) IN ring_carrier(abc_split_mixed r s)`
    ASSUME_TAC THENL
     [EXPAND_TAC "Mon" THEN REWRITE_TAC[abc_split_mixed] THEN
      ASM_SIMP_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; SUBSET_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `(:V)`]
                  RING_HOMOMORPHISM_POLY_CONST) THEN
    REWRITE_TAC[GSYM abc_split_mixed] THEN
    DISCH_THEN(MP_TAC o SPECL [`Phi:(V#num->num)->A`; `Ainv:(V#num->num)->A`] o
               MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[ABC_SPLIT_PAIRING_WP_OPS_LEMMA] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[ABC_SPLIT_MIXED_OPS_LEMMA; RING_MUL_ASSOC; GSYM th]) THEN
    REWRITE_TAC[GSYM ABC_SPLIT_MIXED_OPS_LEMMA] THEN
    SUBGOAL_THEN
     `(Mon:(V->num)->(V#num->num)->A) =
      poly_mul (abc_witt_wp r s)
        (poly_const (abc_witt_wp r s) (poly_1 (r:A ring):(V#num->num)->A)) Mon`
    (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
     [MP_TAC(ISPECL
       [`abc_split_mixed (r:A ring) s:((V->num)->(V#num->num)->A)ring`;
        `Mon:(V->num)->(V#num->num)->A`] RING_MUL_LID) THEN
      ASM_SIMP_TAC[abc_split_mixed; POLY_RING_CLAUSES; poly_1; abc_witt_wp];
      MATCH_MP_TAC ABC_SPLIT_RECT_MUL_RIGHT THEN
      ASM_SIMP_TAC[abc_split_mixed; POLY_CONST; ABC_SPLIT_RECT_C]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient pairing construction of a certificate.                    *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_MIXED_ON_POLY_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool) f.
        f IN ring_carrier(abc_split_mixed_on r s vs)
        ==> f IN ring_carrier(poly_ring (abc_witt_wp r s) vs)`,
  REWRITE_TAC[abc_split_mixed_on; abc_witt_wp; CONJUNCT1 POLY_RING_CLAUSES;
    IN_ELIM_THM] THEN
  REWRITE_TAC[ring_polynomial; ring_powerseries; poly_vars] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  ASM_SMT_TAC[POLY_RING_MONO]);;

let ABC_SPLIT_PAIRING_RMATRIX_MUL_IN_LEMMA = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) (u:M->bool) a b i j.
        i IN s /\ j IN u ==> rmatrix_mul r s t u a b i j IN ring_carrier r`,
  SIMP_TAC[rmatrix_mul; RESTRICTION; RING_SUM]);;

let ABC_SPLIT_HAS_CERT_PAIRING = prove
 (`!p s (r:A ring) (vs:V->bool) (labs:I->bool) (alts:L->bool) (tau:T->bool)
    (Lt:T->num) (z:I->V->num->A) D bound
    (probe:I->L->T#(V->num)->(V->num)->A) first target (x:I->V->A)
    R B Omega d J.
        field r /\ prime p /\ ~(p = 2) /\ FINITE vs /\ FINITE tau /\
        target IN labs /\ first IN alts /\
        (!i v. i IN labs ==> z i v IN ring_carrier(abc_witt_w p s r)) /\
        (!i v. i IN labs ==> x i v IN ring_carrier r) /\
        (!i l t. i IN labs /\ l IN alts /\ t IN tau
                 ==> R i l t IN ring_carrier(abc_split_mixed_on r s vs)) /\
        (!t. t IN tau ==> B t IN ring_carrier(abc_split_mixed_on r s vs)) /\
        (!i. i IN labs ==> Omega i IN ring_carrier(abc_split_mixed_on r s vs)) /\
        (!i l t n m.
            i IN labs /\ l IN alts /\ t IN tau /\
            n IN tr_poly_action_mon vs (Lt t) /\ m IN tr_poly_action_mon vs J
            ==> poly_const r (probe i l (t,n) m) =
                poly_mul (abc_witt_wp r s) (R i l t)
                  (abc_split_ord_shift r s (x i)
                     (tr_mv_polynomial_monomial (abc_witt_wp r s) n
                        (poly_1 r))) m) /\
        (!t. t IN tau ==> abc_split_witt_deg r p D (B t)) /\
        (!t. t IN tau ==> poly_deg (abc_witt_wp r s) (B t) + J <= Lt t) /\
        (!i l. i IN labs /\ l IN alts
               ==> abc_split_rect p s r (z i) d J
                     (ring_sum (abc_split_mixed r s) tau
                        (\t. poly_mul (abc_witt_wp r s) (R i l t)
                               (abc_split_ord_shift r s (x i) (B t))))
                     (Omega i)) /\
        abc_split_normalizes p s r vs (z target) d J (x target)
          (Omega target) /\
        D + d <= bound
        ==> abc_has_cert r p s vs labs alts
              {(t,n) | t IN tau /\ n IN tr_poly_action_mon vs (Lt t)}
              (tr_poly_action_mon vs J) z probe first target bound d`,
  MAP_EVERY X_GEN_TAC
   [`p:num`; `s:num`; `r:A ring`; `vs:V->bool`; `labs:I->bool`;
    `alts:L->bool`; `tt:T->bool`; `Lt:T->num`; `z:I->V->num->A`; `D:real`;
    `bound:real`; `probe:I->L->T#(V->num)->(V->num)->A`; `first:L`;
    `target:I`; `x:I->V->A`; `R:I->L->T->(V->num)->(V#num->num)->A`;
    `B:T->(V->num)->(V#num->num)->A`; `Omega:I->(V->num)->(V#num->num)->A`;
    `d:real`; `J:num`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Vm:(V->num)->(V->num)->(V#num->num)->A`
     (LABEL_TAC "Vm") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    GEN_REWRITE_RULE I [abc_split_normalizes]) THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_CARRIER_LEMMA) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i f. i IN labs /\ f IN ring_carrier(abc_split_mixed r s)
           ==> abc_split_ord_shift (r:A ring) s ((x:I->V->A) i) f IN
               ring_carrier(abc_split_mixed r s)) /\
    (!i f g. i IN labs /\ f IN ring_carrier(abc_split_mixed r s) /\
             g IN ring_carrier(abc_split_mixed r s)
             ==> abc_split_ord_shift (r:A ring) s ((x:I->V->A) i)
                   (ring_mul (abc_split_mixed r s) f g) =
                 ring_mul (abc_split_mixed r s)
                   (abc_split_ord_shift r s (x i) f)
                   (abc_split_ord_shift r s (x i) g))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `i:I` THEN
    ASM_CASES_TAC `(i:I) IN labs` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:num`; `(x:I->V->A) i`]
                  ABC_SPLIT_ORD_SHIFT_HOM_LEMMA) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \m rr. poly_mul (abc_witt_wp r s)
                 ((B:T->(V->num)->(V#num->num)->A) (FST rr))
                 ((Vm:(V->num)->(V->num)->(V#num->num)->A) m) (SND rr)` THEN
  SUBGOAL_THEN
   `!i l m k.
      i IN labs /\ l IN alts /\ m IN tr_poly_action_mon vs J /\
      k IN tr_poly_action_mon vs J
      ==> abc_witt_jet p s r ((z:I->V->num->A) i) d
            (rmatrix_mul (abc_witt_wp r s) (tr_poly_action_mon vs J)
               {t,n | t IN tt /\ n IN tr_poly_action_mon vs (Lt t)}
               (tr_poly_action_mon vs J)
               (G:(V->num)->T#(V->num)->(V#num->num)->A)
               (rmatrix_map (poly_const (r:A ring))
                  {t,n | t IN tt /\ n IN tr_poly_action_mon vs (Lt t)}
                  (tr_poly_action_mon (vs:V->bool) J)
                  ((probe:I->L->T#(V->num)->(V->num)->A) i l)) m k)
            (poly_mul (abc_witt_wp r s)
               ((Omega:I->(V->num)->(V#num->num)->A) i)
               (abc_split_ord_shift r s ((x:I->V->A) i) (Vm m)) k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[]
     `!p s (r:A ring) (zz:V->num->A) d x y w.
        x = y /\ abc_witt_jet p s r zz d y w ==> abc_witt_jet p s r zz d x w`)
    THEN EXISTS_TAC
     `poly_mul (abc_witt_wp r s)
        (ring_sum (abc_split_mixed r s) tt
           (\t. poly_mul (abc_witt_wp r s)
                  ((R:I->L->T->(V->num)->(V#num->num)->A) i l t)
                  (abc_split_ord_shift r s ((x:I->V->A) i) (B t))))
        (abc_split_ord_shift r s (x i)
           ((Vm:(V->num)->(V->num)->(V#num->num)->A) m)) k` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "G" THEN
      ASM_REWRITE_TAC[rmatrix_mul; rmatrix_map; RESTRICTION] THEN
      MP_TAC(ISPECL
       [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `vs:V->bool`;
        `tt:T->bool`; `Lt:T->num`;
        `\v:V. poly_const r ((x:I->V->A) i v):(V#num->num)->A`;
        `(R:I->L->T->(V->num)->(V#num->num)->A) i l`;
        `\t. poly_mul (abc_witt_wp r s) ((B:T->(V->num)->(V#num->num)->A) t)
                      ((Vm:(V->num)->(V->num)->(V#num->num)->A) m)`;
        `k:V->num`;
        `\rr. poly_const r ((probe:I->L->T#(V->num)->(V->num)->A) i l rr k):
                (V#num->num)->A`] ABC_SPLIT_PAIRING_COEFF) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[ABC_SPLIT_MIXED_ON_POLY_LEMMA; abc_split_ord_shift;
                     ABC_SPLIT_MIXED_ON_MUL_LEMMA;
                     ABC_SPLIT_PAIRING_WP_OPS_LEMMA] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[POLY_CONST];
          X_GEN_TAC `t:T` THEN DISCH_TAC THEN
          TRANS_TAC LE_TRANS `poly_deg (abc_witt_wp r s)
            ((B:T->(V->num)->(V#num->num)->A) t) + J` THEN
          ASM_SIMP_TAC[ABC_SPLIT_MIXED_DEG_MUL_LEMMA; LE_REFL]];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `!a a' b b':(V#num->num)->A. a = a' /\ b = b' ==> a' = b' ==> a = b`)
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[FORALL_PAIR_THM; RESTRICTION];
        ALL_TAC] THEN
      AP_THM_TAC THEN
      REWRITE_TAC[GSYM abc_split_mixed; GSYM abc_split_ord_shift; ETA_AX;
                  ABC_SPLIT_MIXED_OPS_LEMMA] THEN
      ASM_SMT_TAC[RING_SUM_RMUL; RING_MUL; RING_SUM_EQ; RING_MUL_ASSOC];
      SUBGOAL_THEN `FINITE(monomial_vars(k:V->num)) /\ monomial_deg k <= J`
      MP_TAC THENL
       [UNDISCH_TAC `(k:V->num) IN tr_poly_action_mon vs J` THEN
        SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial];
        ALL_TAC] THEN
      SPEC_TAC(`k:V->num`,`k:V->num`) THEN
      REWRITE_TAC[GSYM abc_split_rect; ETA_AX] THEN
      MATCH_MP_TAC ABC_SPLIT_RECT_MUL_RIGHT THEN ASM_SIMP_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i m k. i IN labs /\ m IN tr_poly_action_mon vs J
            ==> poly_mul (abc_witt_wp r s)
                  ((Omega:I->(V->num)->(V#num->num)->A) i)
                  (abc_split_ord_shift r s ((x:I->V->A) i)
                     ((Vm:(V->num)->(V->num)->(V#num->num)->A) m)) k IN
                ring_carrier(abc_witt_wp r s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_SPLIT_RECT_COEFF_LEMMA];
    ALL_TAC] THEN
  REWRITE_TAC[abc_has_cert] THEN
  EXISTS_TAC `G:(V->num)->T#(V->num)->(V#num->num)->A` THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:V->num`; `t:T`; `n:V->num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN ASM_SMT_TAC[abc_split_mixed_on;
      ABC_SPLIT_MIXED_ON_MUL_LEMMA];
    EXPAND_TAC "G" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:V->num`; `t:T`; `n:V->num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC ABC_WITT_DEG_MONO THEN EXISTS_TAC `D + d:real` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:num`; `p:num`; `D:real`; `d:real`;
                   `(B:T->(V->num)->(V#num->num)->A) t`;
                   `(Vm:(V->num)->(V->num)->(V#num->num)->A) c`]
                  ABC_SPLIT_WITT_DEG_MUL) THEN
    ASM_SIMP_TAC[abc_split_witt_deg];
    ASM_SMT_TAC[ABC_WITT_JET_TRANS; ABC_SPLIT_PAIRING_RMATRIX_MUL_IN_LEMMA;
      ABC_WITT_JET_SYMM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ABC_WITT_JET_TRANS THEN
    EXISTS_TAC
     `poly_mul (abc_witt_wp r s)
        ((Omega:I->(V->num)->(V#num->num)->A) target)
        (abc_split_ord_shift r s ((x:I->V->A) target)
           ((Vm:(V->num)->(V->num)->(V#num->num)->A) c)) c'` THEN
    ASM_SIMP_TAC[ABC_SPLIT_PAIRING_RMATRIX_MUL_IN_LEMMA; rmatrix_1;
      RESTRICTION] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
    REMOVE_THEN "Vm" (MP_TAC o SPEC `c:V->num`) THEN
    ASM_REWRITE_TAC[abc_split_rect] THEN
    DISCH_THEN(MP_TAC o SPEC `c':V->num` o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(c':V->num) IN tr_poly_action_mon vs J` THEN
      SIMP_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial];
      ALL_TAC] THEN
    REWRITE_TAC[tr_mv_polynomial_monomial; abc_witt_wp;
                POLY_RING_CLAUSES] THEN
    ASM_SMT_TAC[]]);;
