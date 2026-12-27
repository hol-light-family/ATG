(* ========================================================================= *)
(* Proof of the split lemma: from the residual condition to polynomial       *)
(* certificates for the reductions mod p of the integer probes, by           *)
(* separating the ordinary Taylor coordinates (agreement on product jets),   *)
(* a jet inverse of the common polynomial at the target and the coefficient  *)
(* pairing construction of certificates.                                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No constant names the split lemma: it is the theorem                    *)
(*   ABC_RATIONAL_SPLIT_LEMMA. The theorem is polymorphic in the type        *)
(*   variables V and I (the variable and label types) and quantifies over    *)
(*   variable sets vs:V->bool (FINITE vs; the number of the variables is     *)
(*   CARD vs) and label sets labs:I->bool (istar IN labs). It is cited at    *)
(*   V = idx, I = num (ABC/abc_rational_assembly.ml).                        *)
(* - Residuals as in ABC/abc_rational_residual_condition.ml, certificates    *)
(*   as in ABC/abc_certificate.ml, forms, rows and probes as in              *)
(*   ABC/abc_rational_form.ml.                                               *)
(* - The certificate is for the alternatives l < 3 with first alternative    *)
(*   0, the rows abc_rational_form_row vs E Fm eps Td J and the columns      *)
(*   tr_poly_action_mon vs J (J = floor(rho T), abc_nat_floor); the          *)
(*   reductions mod p of the probes are ring_of_int (integer_mod_ring p) of  *)
(*   the entries of abc_rational_form_s.                                     *)
(* - The Witt ring is encoded for odd primes, so the hypothesis on p is      *)
(*   prime p /\ ~(p = 2). The hypothesis ~(s = 0) is implied by 3 <= s.      *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* - The proofs use the pairing, encoding and Hasse power results of         *)
(*   ABC/abc_split_pairing.ml, ABC/abc_split_encode.ml and                   *)
(*   ABC/abc_residual_hasse_power.ml, and lemmas of                          *)
(*   ABC/abc_witt_jet_inverse.ml.                                            *)
(* - Internal lemmas ABC_RATIONAL_SPLIT_FACTORS, _PAIR_CAST,                 *)
(*   _DEG_PRODUCT_POW and helpers; the encoded residual of a product of      *)
(*   powers (_ENCODED_PROD) and the pairing certificate of a diagonal        *)
(*   family (_PAIRING_DIAGONAL) are stated over variables. The jet inverse   *)
(*   of the common polynomial must lie in the slot variables of vs           *)
(*   (hypothesis of ABC_SPLIT_NORMALIZES_WITT): it is                        *)
(*   ABC_RATIONAL_SPLIT_JET_INVERSE_SUB of ABC/abc_witt_jet_inverse.ml.      *)
(*   Divisibility in poly_ring r vs is obtained from divisibility in         *)
(*   poly_ring r (:V) by _DIVIDES_RESTRICT.                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_splitting.ml";;
needs "ABC/abc_residual_hasse_power.ml";;
needs "ABC/abc_split_encode.ml";;
needs "ABC/abc_split_pairing.ml";;
needs "ABC/abc_witt_jet_inverse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_SPLIT_RESTRICT_HOM = prove
 (`!(r:A ring) (vs:V->bool).
        ?pr. ring_homomorphism(poly_ring r (:V),poly_ring r vs) pr /\
             !f. f IN ring_carrier(poly_ring r vs) ==> pr f = f`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `poly_extend ((r:A ring),poly_ring r (vs:V->bool)) (poly_const r)
                (\v:V. if v IN vs then poly_var r v else poly_0 r)` THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_EXTEND; RING_HOMOMORPHISM_POLY_CONST; POLY_VAR; POLY_EXTEND_EQ;
    POLY_EXTEND_ID; RING_0; POLY_RING_CLAUSES]);;

let ABC_RATIONAL_SPLIT_DIVIDES_RESTRICT = prove
 (`!(r:A ring) (vs:V->bool) h q.
        h IN ring_carrier(poly_ring r vs) /\ q IN ring_carrier(poly_ring r vs) /\
        ring_divides (poly_ring r (:V)) h q
        ==> ring_divides (poly_ring r vs) h q`,
  ASM_SMT_TAC[ring_divides; ABC_RATIONAL_SPLIT_RESTRICT_HOM; RING_HOMOMORPHISM_IN_CARRIER;
    RING_HOMOMORPHISM_MUL]);;

let ABC_RATIONAL_SPLIT_MAP_CONST = prove
 (`!(r:A ring) (r':B ring) f c.
        ring_homomorphism(r,r') f
        ==> f o (poly_const r c:(V->num)->A) = poly_const r' (f c)`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_const; RING_HOMOMORPHISM_0]);;

let ABC_RATIONAL_SPLIT_TRANSLATE_MAP = prove
 (`!(r:A ring) (r':B ring) f (u:V->A) G.
        ring_homomorphism(r,r') f /\ (!i. u i IN ring_carrier r) /\
        G IN ring_carrier(poly_ring r (:V))
        ==> f o tr_mv_polynomial_translate r u G =
            tr_mv_polynomial_translate r' (f o u) (f o G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_mv_polynomial_translate] THEN
  SUBGOAL_THEN
   `!i:V. poly_add r (poly_const r ((u:V->A) i)) (poly_var r i) IN
          ring_carrier(poly_ring r (:V))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CLAUSES; RING_ADD; POLY_CONST; POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (:V)`;
                 `poly_ring (r':B ring) (:V)`;
                 `poly_const (r:A ring):A->(V->num)->A`; `(:V)`;
                 `\i:V. poly_add r (poly_const r ((u:V->A) i)) (poly_var r i)`;
                 `\q:(V->num)->A. (f:A->B) o q`; `G:(V->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POLY_RINGS;
                 SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[POLY_EXTEND_COMPOSE_COEFFS; RING_HOMOMORPHISM_POLY_CONST] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:V)` THEN
  ASM_REWRITE_TAC[IN_UNIV; o_THM] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE];
    ASM_SMT_TAC[ABC_RATIONAL_SPLIT_MAP_CONST];
    X_GEN_TAC `v:V` THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:V)`; `poly_ring (r':B ring) (:V)`;
                   `\q:(V->num)->A. (f:A->B) o q`] RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_const r ((u:V->A) v):(V->num)->A`;
                               `poly_var r (v:V):(V->num)->A`]) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV; POLY_RING_CLAUSES; ABC_RATIONAL_SPLIT_MAP_CONST;
      POLY_COMPOSE_HOMOMORPHISM_VAR]]);;

let ABC_RATIONAL_SPLIT_ORDINARY_MIXED_ON = prove
 (`!(r:A ring) s (vs:V->bool) G.
        G IN ring_carrier(poly_ring r vs)
        ==> abc_split_ordinary r G IN ring_carrier(abc_split_mixed_on r s vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_split_mixed_on; abc_split_ordinary;
    CONJUNCT1 POLY_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_polynomial r (G:(V->num)->A)` THEN
    SIMP_TAC[ring_polynomial; ring_powerseries; POLY_CONST; POLY_CONST_EQ_0;
      CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)];
    UNDISCH_TAC `poly_vars r (G:(V->num)->A) SUBSET vs` THEN
    REWRITE_TAC[poly_vars; POLY_CONST_EQ_0;
                CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)]]);;

let ABC_RATIONAL_SPLIT_CONST_MIXED_ON = prove
 (`!(r:A ring) s (vs:V->bool) Phi.
        Phi IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})
        ==> poly_const (abc_witt_wp r s) Phi IN
            ring_carrier(abc_split_mixed_on r s vs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const (abc_witt_wp r s) (Phi:(V#num->num)->A):(V->num)->(V#num->num)->A =
    poly_const (poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) Phi`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_const; abc_witt_wp; POLY_RING_CLAUSES];
    ASM_REWRITE_TAC[abc_split_mixed_on; POLY_CONST]]);;

let ABC_RATIONAL_SPLIT_CENTER_EQ = prove
 (`!p s (u:V->int).
        prime p /\ ~(p = 2) /\ ~(s = 0)
        ==> abc_split_center p s (integer_mod_ring p)
              (\j. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (u j)) =
            ring_of_int (integer_mod_ring p) o u`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; abc_split_center; ABC_WITT_W_BASE; RING_HOMOMORPHISM_RING_OF_INT;
    RING_ENDOMORPHISM_FROBENIUS_ITERATE; ring_endomorphism; INTEGER_MOD_RING_CHAR]);;

let ABC_RATIONAL_SPLIT_EVAL_U_EQ = prove
 (`!p s (g:(V->num)->int).
        poly_extend (integer_mod_ring p,abc_witt_wp (integer_mod_ring p) s)
          (poly_const (integer_mod_ring p))
          (abc_split_base_pow (integer_mod_ring p) p s)
          (ring_of_int (integer_mod_ring p) o g) =
        abc_rational_eval_u p s g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_rational_eval_u] THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                 `abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring`;
                 `ring_of_int (integer_mod_ring p)`;
                 `poly_const (integer_mod_ring p):int->(V#num->num)->int`;
                 `abc_split_base_pow (integer_mod_ring p) p s:V->(V#num->num)->int`;
                 `g:(V->num)->int`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN ANTS_TAC THENL
   [REWRITE_TAC[abc_witt_wp; RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN BINOP_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_RING_OF_INT; abc_witt_wp;
     RING_HOMOMORPHISM_POLY_CONST];
    REWRITE_TAC[FUN_EQ_THM; abc_split_base_pow; abc_witt_wp; POLY_RING_CLAUSES]]);;

let ABC_RATIONAL_SPLIT_DEG_MAP = prove
 (`!(r:A ring) (r':B ring) f (g:(V->num)->A) n.
        ring_homomorphism(r,r') f /\ ring_polynomial r g /\ poly_deg r g <= n
        ==> poly_deg r' (f o g) <= n`,
  ASM_SMT_TAC[RING_POLYNOMIAL; IN_RING_POLYNOMIAL_CARRIER_COMPOSE; o_THM;
    POLY_DEG_LE_EQ; RING_HOMOMORPHISM_0]);;

let ABC_RATIONAL_SPLIT_DEG_PRODUCT_POW = prove
 (`!(r:A ring) (f:K->(V->num)->A) (q:K->num) (c:K->num) s.
        FINITE s
        ==> (!i. i IN s
                 ==> f i IN ring_carrier(poly_ring r (:V)) /\
                     poly_deg r (f i) <= c i)
            ==> poly_deg r
                  (ring_product (poly_ring r (:V)) s
                     (\i. ring_pow (poly_ring r (:V)) (f i) (q i)))
                <= nsum s (\i. q i * c i)`,
  MATCH_ACCEPT_TAC ABC_RATIONAL_FORM_DEG_PRODUCT_POW);;

let ABC_RATIONAL_SPLIT_PRODUCT_POW_IN = prove
 (`!(r:A ring) (vs:V->bool) (t:num->bool) Fs k.
        FINITE t /\ (!e. e IN t ==> Fs e IN ring_carrier(poly_ring r vs))
        ==> ring_product (poly_ring r (:V)) t (\e. poly_pow r (Fs e) (k e)) IN
            ring_carrier(poly_ring r vs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_product (poly_ring (r:A ring) (:V)) (t:num->bool)
      (\e. poly_pow r ((Fs:num->(V->num)->A) e) ((k:num->num) e)) =
    ring_product (poly_ring r (vs:V->bool)) t (\e. poly_pow r (Fs e) (k e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_SPLIT_PRODUCT_I THEN
    ASM_SMT_TAC[POLY_RING_HOMOMORPHISM_I; RING_POW_POLY_RING; RING_POW];
    REWRITE_TAC[RING_PRODUCT]]);;

(* The encoded residual for a product of powers of polynomials g e of degree *)
(* at most n e, with exponents b e lowered by 2 J in the ordinary factor.     *)

let ABC_RATIONAL_SPLIT_ENCODED_PROD = prove
 (`!p s (r:A ring) (vs:V->bool) (t:num->bool) g b n R J d M En wd.
        field r /\ prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        FINITE vs /\ FINITE t /\
        (!e. e IN t
             ==> g e IN ring_carrier(poly_ring r vs) /\ poly_deg r (g e) <= n e) /\
        R IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        d < abc_split_p p s * (&J + &1) /\
        abc_witt_deg r (abc_witt_wt p)
          ((M - sum t (\e. &(b e) * &(n e))) * abc_split_p p s) R /\
        abc_witt_deg r (abc_witt_energy p) En R /\
        En + &(CARD vs) * abc_split_p p s + abc_split_p p s * &2 * &J <= wd
        ==> abc_split_encoded p s r vs d J
              (ring_product (poly_ring r (:V)) t
                 (\e. poly_pow r (g e) (b e - 2 * J)))
              wd
              (abc_nat_ceil(M - &(nsum t (\e. (b e - 2 * J) * n e))))
              (poly_const (abc_witt_wp r s)
                 (poly_mul r
                    (ring_product (abc_witt_wp r s) t
                       (\e. ring_pow (abc_witt_wp r s)
                              (poly_extend (r,abc_witt_wp r s) (poly_const r)
                                 (abc_split_base_pow r p s) (g e))
                              (b e)))
                    R))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = ring_product (poly_ring (r:A ring) (:V)) (t:num->bool)
                    (\e. poly_pow r (g e) (b e - (b e - 2 * J)))` THEN
  ABBREV_TAC `h = ring_product (poly_ring (r:A ring) (:V)) (t:num->bool)
                    (\e. poly_pow r (g e) (b e - 2 * J))` THEN
  SUBGOAL_THEN
   `(h:(V->num)->A) IN ring_carrier(poly_ring r vs) /\
    (a:(V->num)->A) IN ring_carrier(poly_ring r vs) /\
    !e. e IN (t:num->bool) ==> (g:num->(V->num)->A) e IN ring_carrier(poly_ring r (:V))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "a"] THEN
    ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_PRODUCT_POW_IN] THEN
    ASM_MESON_TAC[POLY_RING_MONO; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul r h a =
    ring_product (poly_ring (r:A ring) (:V)) (t:num->bool)
      (\e. poly_pow r (g e) (b e))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "a"] THEN REWRITE_TAC[POLY_CLAUSES] THEN
    ASM_SMT_TAC[RING_PRODUCT_MUL; RING_POW; RING_POW_ADD; RING_PRODUCT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (abc_witt_wp r s) (t:num->bool)
      (\e. ring_pow (abc_witt_wp r s)
             (poly_extend (r,abc_witt_wp r s) (poly_const r)
                (abc_split_base_pow r p s) ((g:num->(V->num)->A) e))
             (b e)) =
    poly_extend (r,abc_witt_wp r s) (poly_const r)
      (abc_split_base_pow r p s) (poly_mul r h a)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM(ISPECL [`r:A ring`; `(:V)`] RING_POW_POLY_RING)] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_PRODUCT_POW THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; ABC_SPLIT_BASE_POW_WP_LEMMA;
      abc_witt_wp; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_SPLIT_ENCODED_RESIDUAL THEN
  MAP_EVERY EXISTS_TAC [`M - sum (t:num->bool) (\e. &(b e) * &((n:num->num) e))`; `En:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `poly_deg r (a:(V->num)->A) <=
      nsum (t:num->bool) (\e. (b e - (b e - 2 * J)) * n e)`
    MP_TAC THENL
     [EXPAND_TAC "a" THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP; RING_POW_POLY_RING]
        ABC_RATIONAL_SPLIT_DEG_PRODUCT_POW) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM REAL_OF_NUM_LE]] THEN
    MP_TAC(SPEC `M - &(nsum (t:num->bool) (\e. (b e - 2 * J) * n e))`
      ABC_NAT_LE_CEIL) THEN
    SUBGOAL_THEN
     `sum (t:num->bool) (\e. &(b e) * &(n e)) =
      &(nsum t (\e. (b e - (b e - 2 * J)) * n e)) +
      &(nsum t (\e. (b e - 2 * J) * n e))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_OF_NUM_ADD; NSUM_ADD; REAL_OF_NUM_SUM; REAL_OF_NUM_MUL; SUM_EQ;
       RIGHT_ADD_DISTRIB];
      REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_RATIONAL_SPLIT_DIVIDES_RESTRICT THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING; ABC_SPLIT_PAIRING_POLY_MUL_LEMMA];
      EXPAND_TAC "h" THEN MATCH_MP_TAC ABC_RESIDUAL_DVD_HASSE_PROD_POW_MUL THEN
      ASM_MESON_TAC[POLY_RING_IMP_POLYNOMIAL]]]);;

let ABC_RATIONAL_SPLIT_FACTORS = prove
 (`!p s (vs:V->bool) (labs:I->bool) E Fm (eps:real) (rho:real) Td (z:I->V->int)
    Phi l R0.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE vs /\
        abc_rational_form vs E Fm /\ l < 3 /\
        &0 <= rho /\ rho <= &1 /\ CARD vs <= Td /\
        R0 IN ring_carrier(poly_ring (integer_mod_ring p)
                             {v:V#num | FST v IN vs /\ SND v < s}) /\
        Phi IN ring_carrier(poly_ring (integer_mod_ring p)
                              {v:V#num | FST v IN vs /\ SND v < s}) /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_wt p)
          ((abc_rational_form_mu E Fm eps l * &Td -
            sum {e | e < E}
              (\e. &(abc_rational_quota eps Td e) *
                   &(abc_rational_form_n Fm l e))) *
           &p pow (s - 1)) R0 /\
        abc_witt_deg (integer_mod_ring p) (abc_witt_energy p)
          ((&s - &1) * (&Td * &p pow (s - 1))) R0 /\
        (!i. i IN labs
             ==> abc_witt_jet p s (integer_mod_ring p)
                   (\j. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                                    (z i j))
                   (rho * (&Td * &p pow (s - 1)))
                   Phi
                   (poly_mul (integer_mod_ring p)
                      (ring_product (abc_witt_wp (integer_mod_ring p) s)
                         {e | e < E}
                         (\e. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                                (abc_rational_eval_u p s
                                   (abc_rational_form_g Fm l e))
                                (abc_rational_quota eps Td e)))
                      R0))
        ==> ?B. B IN ring_carrier(abc_split_mixed_on (integer_mod_ring p) s vs) /\
                abc_split_witt_deg (integer_mod_ring p) p
                  ((&s + &2) * (&Td * &p pow (s - 1))) B /\
                poly_deg (abc_witt_wp (integer_mod_ring p) s) B +
                abc_nat_floor(rho * &Td) <=
                abc_rational_form_l E Fm eps Td (abc_nat_floor(rho * &Td)) l /\
                !i. i IN labs
                    ==> abc_split_rect p s (integer_mod_ring p)
                          (\j. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                                           (z i j))
                          (rho * (&Td * &p pow (s - 1))) (abc_nat_floor(rho * &Td))
                          (abc_split_ord_shift (integer_mod_ring p) s
                             (abc_split_center p s (integer_mod_ring p)
                                (\j. ring_of_int
                                       (abc_witt_w p s (integer_mod_ring p))
                                       (z i j)))
                             (poly_mul (abc_witt_wp (integer_mod_ring p) s)
                                (abc_split_ordinary (integer_mod_ring p)
                                   (ring_of_int (integer_mod_ring p) o
                                    abc_rational_form_h E Fm eps Td
                                      (abc_nat_floor(rho * &Td)) l))
                                B))
                          (poly_const (abc_witt_wp (integer_mod_ring p) s) Phi)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = abc_nat_floor(rho * &Td)` THEN
  SUBGOAL_THEN `&J <= &Td /\ rho * &Td < &J + &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[ABC_NAT_FLOOR_LT] THEN
    TRANS_TAC REAL_LE_TRANS `rho * &Td` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABC_NAT_FLOOR_LE THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = poly_mul (integer_mod_ring p)
          (ring_product (abc_witt_wp (integer_mod_ring p) s) {e | e < E}
             (\e. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                    (abc_rational_eval_u p s
                       (abc_rational_form_g (Fm:(V)abc_rational_form) l e))
                    (abc_rational_quota eps Td e)))
          (R0:(V#num->num)->int)` THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring p) o
    abc_rational_form_h E (Fm:(V)abc_rational_form) eps Td J l =
    ring_product (poly_ring (integer_mod_ring p) (:V)) {e | e < E}
      (\e. poly_pow (integer_mod_ring p)
             (ring_of_int (integer_mod_ring p) o abc_rational_form_g Fm l e)
             (abc_rational_quota eps Td e - 2 * J))`
  SUBST1_TAC THENL
   [REWRITE_TAC[abc_rational_form_h; abc_rational_quota_prime] THEN
    MP_TAC(ISPECL [`poly_ring integer_ring (:V)`;
                   `poly_ring (integer_mod_ring p) (:V)`;
                   `\q:(V->num)->int. ring_of_int (integer_mod_ring p) o q`;
                   `{e:num | e < E}`;
                   `abc_rational_form_g (Fm:(V)abc_rational_form) l`;
                   `\e. abc_rational_quota eps Td e - 2 * J`]
      RING_HOMOMORPHISM_PRODUCT_POW) THEN
    ANTS_TAC THENL
     [SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
               FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[abc_rational_form; POLY_RING_IMP_POLYNOMIAL; RING_POLYNOMIAL];
      REWRITE_TAC[RING_POW_POLY_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`; `vs:V->bool`; `{e:num | e < E}`;
    `\e. ring_of_int (integer_mod_ring p) o
         abc_rational_form_g (Fm:(V)abc_rational_form) l e`;
    `abc_rational_quota eps Td`; `abc_rational_form_n (Fm:(V)abc_rational_form) l`;
    `R0:(V#num->num)->int`; `J:num`; `rho * (&Td * &p pow (s - 1))`;
    `abc_rational_form_mu E (Fm:(V)abc_rational_form) eps l * &Td`;
    `(&s - &1) * (&Td * &p pow (s - 1))`; `(&s + &2) * (&Td * &p pow (s - 1))`]
   ABC_RATIONAL_SPLIT_ENCODED_PROD) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; abc_split_p;
    FINITE_NUMSEG_LT; IN_ELIM_THM; ABC_RATIONAL_SPLIT_EVAL_U_EQ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[abc_rational_form; IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
        RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ABC_RATIONAL_SPLIT_DEG_MAP;
        POLY_RING_IMP_POLYNOMIAL];
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_LT_RMUL;
        REAL_POW_LT; REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ];
      SUBGOAL_THEN
       `&(CARD (vs:V->bool)) * &p pow (s - 1) <= &Td * &p pow (s - 1) /\
        &J * &p pow (s - 1) <= &Td * &p pow (s - 1)`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[abc_split_encoded; GSYM abc_rational_quota_prime;
    GSYM abc_rational_form_deg_h] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:(V->num)->(V#num->num)->int` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[abc_rational_form_l];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\j:V. ring_of_int (abc_witt_w p s (integer_mod_ring p)) ((z:I->V->int) i j)`) THEN
  REWRITE_TAC[RING_OF_INT] THEN
  ABBREV_TAC
   `x = abc_split_center p s (integer_mod_ring p)
          (\j:V. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                   ((z:I->V->int) i j))` THEN
  SUBGOAL_THEN `!j:V. x j IN ring_carrier(integer_mod_ring p)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[ABC_SPLIT_ENCODE_CENTER_LEMMA; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(R0:(V#num->num)->int) IN ring_carrier(abc_witt_wp (integer_mod_ring p) s) /\
    Phi IN ring_carrier(abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_SUB_WP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:(V#num->num)->int) IN ring_carrier(abc_witt_wp (integer_mod_ring p) s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[ABC_WITT_WP_CLOSED; RING_PRODUCT]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_SPLIT_ORD_SHIFT_C] THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_SPLIT_RECT_TRANS THEN
  EXISTS_TAC
   `poly_const (abc_witt_wp (integer_mod_ring p) s) (W:(V#num->num)->int):
    (V->num)->(V#num->num)->int` THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_SPLIT_ORD_SHIFT_HOM_LEMMA; ABC_SPLIT_MIXED_OPS_LEMMA; RING_MUL;
      RING_HOMOMORPHISM_IN_CARRIER; ABC_SPLIT_ORDINARY_HOM_LEMMA; RING_PRODUCT;
      ABC_SPLIT_MIXED_ON_SUBSET];
    ASM_REWRITE_TAC[abc_split_mixed; POLY_CONST];
    ASM_REWRITE_TAC[abc_split_mixed; POLY_CONST];
    ASM_SMT_TAC[ABC_SPLIT_RECT_C; RING_OF_INT; ABC_WITT_JET_SYMM]]);;

let ABC_RATIONAL_SPLIT_MAP_MONOMIAL = prove
 (`!(r:A ring) (r':B ring) f (n:V->num) c.
        ring_homomorphism(r,r') f
        ==> f o tr_mv_polynomial_monomial r n c =
            tr_mv_polynomial_monomial r' n (f c)`,
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; tr_mv_polynomial_monomial; RING_HOMOMORPHISM_0]);;

let ABC_RATIONAL_SPLIT_PAIR_CAST = prove
 (`!p s (u:V->int) (H:(V->num)->int) n m.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        H IN ring_carrier(poly_ring integer_ring (:V)) /\
        FINITE(monomial_vars n)
        ==> poly_const (integer_mod_ring p)
              (ring_of_int (integer_mod_ring p)
                 (tr_mv_polynomial_translate integer_ring u
                    (poly_mul integer_ring H
                       (tr_mv_polynomial_monomial integer_ring n (&1))) m)) =
            poly_mul (abc_witt_wp (integer_mod_ring p) s)
              (abc_split_ordinary (integer_mod_ring p)
                 (tr_mv_polynomial_translate (integer_mod_ring p)
                    (ring_of_int (integer_mod_ring p) o u)
                    (ring_of_int (integer_mod_ring p) o H)))
              (abc_split_ord_shift (integer_mod_ring p) s
                 (ring_of_int (integer_mod_ring p) o u)
                 (tr_mv_polynomial_monomial (abc_witt_wp (integer_mod_ring p) s) n
                    (poly_1 (integer_mod_ring p))))
              m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial integer_ring (n:V->num) (&1) IN
    ring_carrier(poly_ring integer_ring (:V)) /\
    ring_of_int (integer_mod_ring p) o (H:(V->num)->int) IN
    ring_carrier(poly_ring (integer_mod_ring p) (:V)) /\
    tr_mv_polynomial_monomial (integer_mod_ring p) (n:V->num)
      (ring_1 (integer_mod_ring p)) IN
    ring_carrier(poly_ring (integer_mod_ring p) (:V))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; INTEGER_RING; RING_1;
     IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM o_THM] THEN
  REWRITE_TAC[GSYM ABC_SPLIT_COEFF_ORDINARY] THEN AP_THM_TAC THEN
  ASM_SIMP_TAC(map (fun th -> MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] th)
      (ISPEC `integer_mod_ring p` RING_HOMOMORPHISM_INTEGER_RING_OF_INT))
     [ABC_RATIONAL_SPLIT_TRANSLATE_MAP; POLY_COMPOSE_HOMOMORPHISM_MUL;
      ABC_RATIONAL_SPLIT_MAP_MONOMIAL] @
    [INTEGER_RING; IN_UNIV; ABC_SPLIT_PAIRING_POLY_MUL_LEMMA;
     RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL; RING_OF_INT_1]) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `s:num`] ABC_SPLIT_ORDINARY_HOM_LEMMA) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(:V)`;
                 `ring_of_int (integer_mod_ring p) o (u:V->int)`]
    TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM) THEN
  REWRITE_TAC[o_THM; RING_OF_INT; IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
    MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_THM; abc_split_mixed; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
  ASM_SIMP_TAC[ABC_SPLIT_ORDINARY_TRANSLATE; ABC_SPLIT_ORDINARY_MONOMIAL; poly_1; o_THM;
    RING_OF_INT; RING_POLYNOMIAL]);;

let ABC_RATIONAL_SPLIT_H_IN = prove
 (`!p (vs:V->bool) E Fm (eps:real) Td J l.
        abc_rational_form vs E Fm /\ l < 3
        ==> ring_of_int (integer_mod_ring p) o
            abc_rational_form_h E Fm eps Td J l IN
            ring_carrier(poly_ring (integer_mod_ring p) vs)`,
  MESON_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
            ABC_RATIONAL_PROBES_H_IN]);;

(* A sum whose terms have a left factor that vanishes off one index.          *)

let ABC_RATIONAL_SPLIT_SUM_DIAGONAL = prove
 (`!(r:A ring) (s:K->bool) l a c.
        l IN s /\ a IN ring_carrier r /\ (!t. t IN s ==> c t IN ring_carrier r)
        ==> ring_sum r s (\t. ring_mul r (if t = l then a else ring_0 r) (c t)) =
            ring_mul r a (c l)`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
   `ring_sum r s (\t:K. if t = l then ring_mul r a (c l) else ring_0 r:A)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

(* The pairing certificate for a diagonal family: the alternative l is paired *)
(* with the translate of one ordinary polynomial H l.                        *)

let ABC_RATIONAL_SPLIT_PAIRING_DIAGONAL = prove
 (`!p s (r:A ring) (vs:V->bool) (labs:I->bool) (alts:num->bool) Lt z D bound
    probe first target x H B Omega d J.
        field r /\ prime p /\ ~(p = 2) /\ FINITE vs /\ FINITE alts /\
        target IN labs /\ first IN alts /\
        (!i v. i IN labs ==> z i v IN ring_carrier(abc_witt_w p s r)) /\
        (!i v. i IN labs ==> x i v IN ring_carrier r) /\
        (!l. l IN alts ==> H l IN ring_carrier(poly_ring r vs)) /\
        (!t. t IN alts ==> B t IN ring_carrier(abc_split_mixed_on r s vs)) /\
        (!i. i IN labs ==> Omega i IN ring_carrier(abc_split_mixed_on r s vs)) /\
        (!i l t n m.
             i IN labs /\ l IN alts /\ t IN alts /\ FINITE(monomial_vars n)
             ==> poly_const r (probe i l (t,n) m) =
                 if t = l
                 then poly_mul (abc_witt_wp r s)
                        (abc_split_ordinary r
                           (tr_mv_polynomial_translate r (x i) (H l)))
                        (abc_split_ord_shift r s (x i)
                           (tr_mv_polynomial_monomial (abc_witt_wp r s) n (poly_1 r)))
                        m
                 else poly_const r (ring_0 r)) /\
        (!t. t IN alts ==> abc_split_witt_deg r p D (B t)) /\
        (!t. t IN alts ==> poly_deg (abc_witt_wp r s) (B t) + J <= Lt t) /\
        (!i l. i IN labs /\ l IN alts
               ==> abc_split_rect p s r (z i) d J
                     (abc_split_ord_shift r s (x i)
                        (poly_mul (abc_witt_wp r s)
                           (abc_split_ordinary r (H l)) (B l)))
                     (Omega i)) /\
        abc_split_normalizes p s r vs (z target) d J (x target) (Omega target) /\
        D + d <= bound
        ==> abc_has_cert r p s vs labs alts
              {t,n | t IN alts /\ n IN tr_poly_action_mon vs (Lt t)}
              (tr_poly_action_mon vs J) z probe first target bound d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_SPLIT_HAS_CERT_PAIRING THEN
  MAP_EVERY EXISTS_TAC
   [`D:real`; `x:I->V->A`;
    `\(i:I) (l:num) (t:num).
        if t = l
        then abc_split_ordinary r (tr_mv_polynomial_translate r (x i) (H l))
        else poly_0 (abc_witt_wp (r:A ring) s):(V->num)->(V#num->num)->A`;
    `B:num->(V->num)->(V#num->num)->A`; `Omega:I->(V->num)->(V#num->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i l. i IN labs /\ l IN alts
          ==> ring_polynomial r ((H:num->(V->num)->A) l) /\
              (!v. (x:I->V->A) i v IN ring_carrier r) /\
              ring_homomorphism(abc_split_mixed r s,abc_split_mixed r s)
                (abc_split_ord_shift r s (x i)) /\
              abc_split_ordinary r (H l) IN ring_carrier(abc_split_mixed r s) /\
              (B:num->(V->num)->(V#num->num)->A) l IN
              ring_carrier(abc_split_mixed r s)`
  (LABEL_TAC "typing") THENL
   [ASM_SMT_TAC[ABC_SPLIT_ORD_SHIFT_HOM_LEMMA;
      ABC_SPLIT_MIXED_CARRIER_LEMMA];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[ABC_SPLIT_ENCODE_MIXED_ON_LEMMA] THEN
    MATCH_MP_TAC ABC_RATIONAL_SPLIT_ORDINARY_MIXED_ON THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (vs:V->bool)` THEN
    ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM];
    REWRITE_TAC[tr_poly_action_mon; IN_ELIM_THM; monomial] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; abc_split_mixed;
      TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; abc_witt_wp; RING_1; POLY_RING_CLAUSES;
      RING_POLYNOMIAL; POLY_MUL_0; poly_0; poly_const];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:I`; `l:num`] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "abc_split_rect")) (concl th))) THEN
    REMOVE_THEN "typing" (MP_TAC o SPECL [`i:I`; `l:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_SPLIT_ORDINARY_TRANSLATE; ABC_SPLIT_MIXED_OPS_LEMMA] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ABC_RATIONAL_SPLIT_SUM_DIAGONAL THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; ABC_SPLIT_MIXED_ON_SUBSET; SUBSET]]);;

let ABC_RATIONAL_SPLIT_LEMMA = prove
 (`!p s (vs:V->bool) (labs:I->bool) E (Fm:(V)abc_rational_form) (eps:real)
     (rho:real) Td (z:I->V->int) istar.
       prime p /\ ~(p = 2) /\ ~(s = 0) /\
       FINITE vs /\ abc_rational_form vs E Fm /\ istar IN labs /\
       abc_rational_has_residual p s vs labs E Fm eps rho Td z istar /\
       3 <= s /\ &0 <= rho /\ rho <= &1 /\ CARD vs <= Td
       ==> abc_has_cert (integer_mod_ring p) p s vs labs {l | l < 3}
             (abc_rational_form_row vs E Fm eps Td (abc_nat_floor(rho * &Td)))
             (tr_poly_action_mon vs (abc_nat_floor(rho * &Td)))
             (\i j. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (z i j))
             (\i l r c. ring_of_int (integer_mod_ring p)
                          (abc_rational_form_s E Fm eps Td
                             (abc_nat_floor(rho * &Td)) (z i) l r c))
             0 istar
             (&s pow 2 * (&Td * &p pow (s - 1)))
             (rho * (&Td * &p pow (s - 1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abc_rational_has_residual]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi:(V#num->num)->int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `vs:V->bool`; `labs:I->bool`; `E:num`;
                 `Fm:(V)abc_rational_form`; `eps:real`; `rho:real`; `Td:num`;
                 `z:I->V->int`; `Phi:(V#num->num)->int`]
    ABC_RATIONAL_SPLIT_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(!l:num R:C. A l /\ P l R ==> ?B:D. Q l B)
    ==> (!l. A l ==> ?R. P l R) ==> ?B. !l. A l ==> Q l (B l)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num->(V->num)->(V#num->num)->int` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `integer_mod_ring p`; `vs:V->bool`;
                 `\j:V. ring_of_int (abc_witt_w p s (integer_mod_ring p))
                          ((z:I->V->int) istar j)`;
                 `rho * (&Td * &p pow (s - 1))`; `Phi:(V#num->num)->int`]
    ABC_RATIONAL_SPLIT_JET_INVERSE_SUB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT; FIELD_UNIT; FIELD_INTEGER_MOD_RING; ABC_WITT_WAEVAL_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `Ainv:(V#num->num)->int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`p:num`; `s:num`; `integer_mod_ring p`; `vs:V->bool`; `labs:I->bool`;
    `{l:num | l < 3}`;
    `\t. abc_rational_form_l E (Fm:(V)abc_rational_form) eps Td
           (abc_nat_floor(rho * &Td)) t`;
    `\i j. ring_of_int (abc_witt_w p s (integer_mod_ring p)) ((z:I->V->int) i j)`;
    `(&s + &2) * (&Td * &p pow (s - 1))`; `&s pow 2 * (&Td * &p pow (s - 1))`;
    `\i l r c. ring_of_int (integer_mod_ring p)
                 (abc_rational_form_s E (Fm:(V)abc_rational_form) eps Td
                    (abc_nat_floor(rho * &Td)) ((z:I->V->int) i) l r c)`;
    `0`; `istar:I`;
    `\i:I. ring_of_int (integer_mod_ring p) o (z:I->V->int) i`;
    `\l. ring_of_int (integer_mod_ring p) o
         abc_rational_form_h E (Fm:(V)abc_rational_form) eps Td
           (abc_nat_floor(rho * &Td)) l`;
    `B:num->(V->num)->(V#num->num)->int`;
    `\i:I. (poly_const (abc_witt_wp (integer_mod_ring p) s):
               ((V#num->num)->int)->(V->num)->(V#num->num)->int)
             (Phi:(V#num->num)->int)`;
    `rho * (&Td * &p pow (s - 1))`; `abc_nat_floor(rho * &Td)`]
   ABC_RATIONAL_SPLIT_PAIRING_DIAGONAL) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM abc_rational_form_row] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_NUMSEG_LT; RING_OF_INT; o_THM; ARITH;
    ABC_RATIONAL_SPLIT_H_IN; ABC_RATIONAL_SPLIT_CONST_MIXED_ON] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[abc_rational_form_s; ABC_RATIONAL_SPLIT_PAIR_CAST; abc_rational_form_h;
     RING_PRODUCT; RING_OF_INT_0];
    REPEAT STRIP_TAC THEN REMOVE_THEN "B" (MP_TAC o SPEC `l:num`) THEN
    ASM_SIMP_TAC[ABC_RATIONAL_SPLIT_CENTER_EQ; ETA_AX];
    ASM_SIMP_TAC[ABC_SPLIT_NORMALIZES_WITT; FIELD_INTEGER_MOD_RING; RING_OF_INT; o_THM];
    REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC(REAL_ARITH
     `rho <= &1 /\ s + &3 <= s pow 2 ==> (s + &2) + rho <= s pow 2`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    TRANS_TAC LE_TRANS `3 * s` THEN
    ASM_REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN ASM_ARITH_TAC]);;
