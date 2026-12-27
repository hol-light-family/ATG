(* ========================================================================= *)
(* Low-degree representatives with a prescribed divisor. A mixed polynomial  *)
(* Phi is encoded with factor h (abc_split_encoded) when some B of bounded   *)
(* Witt degree and total degree has ordinary h times B equal to Phi on all   *)
(* product jets (after the translation by the center of every Witt point).   *)
(* Encodings are closed under sums (ABC_SPLIT_ENCODED_ADD, _SUM); a term m   *)
(* times the base-power evaluation of h g is encoded when the low Taylor     *)
(* coefficients of h g keep the factor h (ABC_SPLIT_ENCODED_TERM); after     *)
(* separating base powers by ABC_SPLIT_FACTOR_BASE, so is a prescribed       *)
(* factor h a on base powers times a residual R with bounds for degree and   *)
(* energy (ABC_SPLIT_ENCODED_RESIDUAL).                                      *)
(*                                                                           *)
(*   abc_split_encoded p s r vs d J h wd td Phi                              *)
(*                         Phi is encoded with factor h (wd, td: the bounds  *)
(*                         for the Witt degree and the total degree of B)    *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_split_core.ml and                        *)
(* ABC/abc_split_displacement.ml).                                           *)
(* - The variables are a set vs:V->bool (an explicit argument of             *)
(*   abc_split_encoded), as for the certificates of ABC/abc_certificate.ml,  *)
(*   whose users take the witnesses B: the witness B is typed, B IN          *)
(*   ring_carrier(abc_split_mixed_on r s vs); likewise the polynomials h, g, *)
(*   a, q are in poly_ring r vs and m, R are in the polynomial ring of the   *)
(*   slots (i,j) with i IN vs and j < s (hypotheses). The ring operations    *)
(*   are those of abc_split_mixed r s and abc_witt_wp r s.                   *)
(* - abc_split_encoded: the Witt points are quantified as                    *)
(*   !z. (!i. z i IN ring_carrier(abc_witt_w p s r)) ==> ...; the total      *)
(*   degree of B is poly_deg (abc_witt_wp r s) B; ordinary h times B is      *)
(*   poly_mul (abc_witt_wp r s) (abc_split_ordinary r h) B; p, s and the     *)
(*   ring r are explicit. That Phi is a mixed polynomial is a hypothesis of  *)
(*   the lemmas.                                                             *)
(* - The hypotheses: field r (used for the integral domain property in       *)
(*   ABC_SPLIT_ENCODED_TERM); prime p /\ ~(p = 2) (the prime 2 is excluded   *)
(*   in ABC/abc_witt_vec.ml); ~(s = 0); ring_char r = p.                     *)
(* - The base-power evaluation of a polynomial q is                          *)
(*   poly_extend (r,abc_witt_wp r s) (poly_const r) (abc_split_base_pow r p  *)
(*   s) q; the constants of the mixed polynomials are                        *)
(*   poly_const (abc_witt_wp r s); products in abc_witt_wp r s are           *)
(*   poly_mul r. That h divides the Taylor coefficient of q at k is          *)
(*   ring_divides (poly_ring r vs) h (tr_mv_polynomial_hasse r k q)          *)
(*   (divisibility in poly_ring r vs), for the k of finite support with      *)
(*   monomial_deg k <= 2 J.                                                  *)
(* - ABC_SPLIT_ENCODED_RESIDUAL: the set vs is finite (FINITE vs) and the    *)
(*   number of the variables is CARD vs.                                     *)
(* - Proofs: ABC_SPLIT_ENCODED_TERM expands by ABC_SPLIT_TAYLOR and treats   *)
(*   each Taylor coefficient: below 2 J the divisor h is removed (the        *)
(*   quotient bounds come from ABC_SPLIT_TOTAL_DEGREE_HASSE_QUOT), above 2 J *)
(*   the displacement vanishes on the product jets                           *)
(*   (ABC_SPLIT_RECT_DISPLACEMENT); ABC_SPLIT_ENCODED_RESIDUAL expands R in  *)
(*   monomials over its support (ABC_SPLIT_ENCODE_AS_SUM_LEMMA) and applies  *)
(*   ABC_SPLIT_FACTOR_BASE to each. Auxiliary lemmas:                        *)
(*   ABC_SPLIT_ENCODE_CENTER_LEMMA, _OS_HOM_LEMMA, _MIXED_ON_LEMMA,          *)
(*   _HASSE_SUPPORT_LEMMA, _HASSE_VARS_LEMMA, _MIXED_ON_MUL_LEMMA,           *)
(*   _DISP_MIXED_ON_LEMMA, _REARRANGE_LEMMA, _AS_SUM_LEMMA, _OS_IN_LEMMA,    *)
(*   _OS_ZERO_LEMMA, _SHIFT_MUL_ZERO_LEMMA (the translation by the center on *)
(*   carriers, on zero and on multiples of a displacement that vanishes on   *)
(*   the jets). The membership side conditions are discharged with           *)
(*   ABC_SPLIT_MIXED_CARRIER_LEMMA, _OPS_LEMMA, _ON_HOM_LEMMA and            *)
(*   _DEG_MUL_LEMMA of ABC/abc_split_core.ml.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_split_displacement.ml";;
needs "ABC/abc_split_factor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Encoded mixed polynomials.                                                *)
(* ------------------------------------------------------------------------- *)

let abc_split_encoded = new_definition
 `abc_split_encoded (p:num) (s:num) (r:A ring) (vs:V->bool) (d:real)
                    (J:num) (h:(V->num)->A) (wd:real) (td:num)
                    (Phi:(V->num)->(V#num->num)->A) <=>
    ?B. B IN ring_carrier(abc_split_mixed_on r s vs) /\
        abc_split_witt_deg r p wd B /\
        poly_deg (abc_witt_wp r s) B <= td /\
        !z. (!i. z i IN ring_carrier(abc_witt_w p s r))
            ==> abc_split_rect p s r z d J
                  (abc_split_ord_shift r s (abc_split_center p s r z)
                     (poly_mul (abc_witt_wp r s) (abc_split_ordinary r h) B))
                  (abc_split_ord_shift r s (abc_split_center p s r z) Phi)`;;

let ABC_SPLIT_ENCODE_CENTER_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> !i. abc_split_center p s r z i IN ring_carrier r`,
  MATCH_ACCEPT_TAC ABC_SPLIT_CENTER_LEMMA);;

let ABC_SPLIT_ENCODE_OS_HOM_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> ring_homomorphism(abc_split_mixed r s,abc_split_mixed r s)
              (abc_split_ord_shift r s (abc_split_center p s r z))`,
  ASM_SMT_TAC[ABC_SPLIT_ORD_SHIFT_HOM_LEMMA; ABC_SPLIT_ENCODE_CENTER_LEMMA]);;

let ABC_SPLIT_ENCODE_MIXED_ON_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool).
        poly_0 (abc_witt_wp r s) IN ring_carrier(abc_split_mixed_on r s vs) /\
        !f g. f IN ring_carrier(abc_split_mixed_on r s vs) /\
              g IN ring_carrier(abc_split_mixed_on r s vs)
              ==> poly_add (abc_witt_wp r s) f g IN
                  ring_carrier(abc_split_mixed_on r s vs)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_ON_HOM_LEMMA) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
                       MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
  ASM_SMT_TAC[I_THM; ABC_SPLIT_MIXED_OPS_LEMMA; RING_0; RING_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The translation by the center on the mixed ring.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_ENCODE_OS_IN_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A) f.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s)
        ==> abc_split_ord_shift r s (abc_split_center p s r z) f IN
            ring_carrier(abc_split_mixed r s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_ENCODE_OS_HOM_LEMMA) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let ABC_SPLIT_ENCODE_OS_ZERO_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> abc_split_ord_shift r s (abc_split_center p s r z)
              (poly_0 (abc_witt_wp r s)) = poly_0 (abc_witt_wp r s)`,
  ASM_SMT_TAC[ABC_SPLIT_ENCODE_OS_HOM_LEMMA; RING_HOMOMORPHISM_0;
    ABC_SPLIT_MIXED_OPS_LEMMA]);;

let ABC_SPLIT_ENCODE_SHIFT_MUL_ZERO_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A) d J u f.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        u IN ring_carrier(abc_split_mixed r s) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        abc_split_rect p s r z d J
          (abc_split_ord_shift r s (abc_split_center p s r z) f)
          (poly_0 (abc_witt_wp r s))
        ==> abc_split_rect p s r z d J
              (abc_split_ord_shift r s (abc_split_center p s r z)
                 (poly_mul (abc_witt_wp r s) u f))
              (poly_0 (abc_witt_wp r s))`,
  ASM_SMT_TAC[ABC_SPLIT_ENCODE_OS_HOM_LEMMA; ABC_SPLIT_MIXED_OPS_LEMMA;
    RING_HOMOMORPHISM_MUL; ABC_SPLIT_RECT_MUL_LEFT;
    ABC_SPLIT_ENCODE_OS_IN_LEMMA; RING_0; RING_MUL_RZERO]);;

let ABC_SPLIT_ENCODED_OF_RECT_ZERO = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td Phi.
        prime p /\ ~(p = 2) /\ ring_polynomial r h /\
        Phi IN ring_carrier(abc_split_mixed r s) /\
        (!z. (!i. z i IN ring_carrier(abc_witt_w p s r))
             ==> abc_split_rect p s r z d J
                   (abc_split_ord_shift r s (abc_split_center p s r z) Phi)
                   (poly_0 (abc_witt_wp r s)))
        ==> abc_split_encoded p s r vs d J h wd td Phi`,
  ASM_SMT_TAC[abc_split_encoded; ABC_SPLIT_ENCODE_MIXED_ON_LEMMA;
    ABC_SPLIT_WITT_DEG_ZERO; poly_0; POLY_DEG_CONST;
    ABC_SPLIT_MIXED_CARRIER_LEMMA; ABC_SPLIT_MIXED_OPS_LEMMA; RING_MUL_RZERO;
    ABC_SPLIT_ENCODE_OS_ZERO_LEMMA; ABC_SPLIT_RECT_SYMM;
    ABC_SPLIT_ENCODE_OS_IN_LEMMA]);;

let ABC_SPLIT_ENCODED_ZERO = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td.
        prime p /\ ~(p = 2) /\ ring_polynomial r h
        ==> abc_split_encoded p s r vs d J h wd td (poly_0 (abc_witt_wp r s))`,
  ASM_SMT_TAC[ABC_SPLIT_ENCODED_OF_RECT_ZERO; ABC_SPLIT_ENCODE_OS_ZERO_LEMMA;
    ABC_SPLIT_MIXED_OPS_LEMMA; RING_0; ABC_SPLIT_RECT_REFL]);;

let ABC_SPLIT_ENCODED_ADD = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td Phi Phi'.
        prime p /\ ~(p = 2) /\ ring_polynomial r h /\
        Phi IN ring_carrier(abc_split_mixed r s) /\
        Phi' IN ring_carrier(abc_split_mixed r s) /\
        abc_split_encoded p s r vs d J h wd td Phi /\
        abc_split_encoded p s r vs d J h wd td Phi'
        ==> abc_split_encoded p s r vs d J h wd td
              (poly_add (abc_witt_wp r s) Phi Phi')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_split_encoded] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `B:(V->num)->(V#num->num)->A` STRIP_ASSUME_TAC)
           (X_CHOOSE_THEN `B':(V->num)->(V#num->num)->A`
             STRIP_ASSUME_TAC))))))) THEN
  EXISTS_TAC `poly_add (abc_witt_wp r s) B (B':(V->num)->(V#num->num)->A)` THEN
  ASM_SMT_TAC[ABC_SPLIT_ENCODE_MIXED_ON_LEMMA; ABC_SPLIT_WITT_DEG_ADD;
    ABC_SPLIT_MIXED_CARRIER_LEMMA; POLY_DEG_ADD_LE; abc_split_mixed;
    ABC_SPLIT_ENCODE_OS_HOM_LEMMA; RING_HOMOMORPHISM_ADD;
    ABC_SPLIT_MIXED_OPS_LEMMA; RING_ADD_LDISTRIB; ABC_SPLIT_RECT_ADD;
    ABC_SPLIT_ENCODE_OS_IN_LEMMA]);;

let ABC_SPLIT_ENCODED_SUM = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td (t:K->bool) a.
        prime p /\ ~(p = 2) /\ ring_polynomial r h /\ FINITE t /\
        (!i. i IN t
             ==> a i IN ring_carrier(abc_split_mixed r s) /\
                 abc_split_encoded p s r vs d J h wd td (a i))
        ==> abc_split_encoded p s r vs d J h wd td
              (ring_sum (abc_split_mixed r s) t a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; abc_split_mixed; POLY_RING_CLAUSES;
     ABC_SPLIT_ENCODED_ZERO];
    MAP_EVERY X_GEN_TAC [`i0:K`; `u:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES;
      abc_split_mixed; POLY_RING_CLAUSES; ABC_SPLIT_ENCODED_ADD; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* One term after separating base powers.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_ENCODE_HASSE_SUPPORT_LEMMA = prove
 (`!(r:A ring) (p:(V->num)->A).
        ring_polynomial r p
        ==> FINITE {k | ~(tr_mv_polynomial_hasse r k p = poly_0 r)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\m:V->num. {k | monomial_divides k m})
                  {m | ~((p:(V->num)->A) m = ring_0 r)})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[FINITE_IMAGE;
     ring_polynomial; MONOMIAL_FINITE_DIVISORS; ring_powerseries; INFINITE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `k:V->num` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM; tr_mv_polynomial_hasse] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:V->num`) THEN
    EXISTS_TAC `monomial_mul (n:V->num) k` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `~(ring_mul r (ring_of_num r (tr_finsupp_choose (monomial_mul n k) k))
          ((p:(V->num)->A) (monomial_mul n k)) =
          poly_0 r (n:V->num))` THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      SIMP_TAC[poly_0; poly_const; COND_ID; RING_MUL_RZERO; RING_OF_NUM];
      ASM_SIMP_TAC[MONOMIAL_DIVIDES_LMUL; monomial_divides; LE_REFL]]]);;

let ABC_SPLIT_ENCODE_HASSE_VARS_LEMMA = prove
 (`!(r:A ring) (vs:V->bool) k p.
        p IN ring_carrier(poly_ring r vs) /\
        ~(tr_mv_polynomial_hasse r k p = poly_0 r)
        ==> FINITE(monomial_vars k) /\ monomial_vars k SUBSET vs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~(tr_mv_polynomial_hasse (r:A ring) (k:V->num) p = poly_0 r)`
    THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM; tr_mv_polynomial_hasse] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:V->num`) THEN
  SUBGOAL_THEN `~((p:(V->num)->A) (monomial_mul n k) = ring_0 r)` MP_TAC THENL
   [UNDISCH_TAC
     `~(ring_mul r (ring_of_num r (tr_finsupp_choose (monomial_mul n k) k))
        ((p:(V->num)->A) (monomial_mul n k)) =
        poly_0 r (n:V->num))` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    SIMP_TAC[poly_0; poly_const; COND_ID; RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[POLY_MONOMIALS; monomial; MONOMIAL_VARS_MUL; FINITE_UNION]);;

let ABC_SPLIT_ENCODE_MIXED_ON_MUL_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool) f g.
        f IN ring_carrier(abc_split_mixed_on r s vs) /\
        g IN ring_carrier(abc_split_mixed_on r s vs)
        ==> poly_mul (abc_witt_wp r s) f g IN
            ring_carrier(abc_split_mixed_on r s vs)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ABC_SPLIT_MIXED_ON_HOM_LEMMA; I_THM;
    ABC_SPLIT_MIXED_OPS_LEMMA; RING_MUL]);;

let ABC_SPLIT_ENCODE_DISP_MIXED_ON_LEMMA = prove
 (`!(r:A ring) p s (vs:V->bool) k.
        ~(s = 0) /\ FINITE(monomial_vars k) /\ monomial_vars k SUBSET vs
        ==> abc_split_displacement r p s k IN
            ring_carrier(abc_split_mixed_on r s vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_displacement; abc_split_disp]
  THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_ON_HOM_LEMMA) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(GSYM(REWRITE_RULE[I_THM; I_O_ID]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th))) THEN
    ASSUME_TAC(GSYM(REWRITE_RULE[I_THM; GSYM ABC_SPLIT_MIXED_OPS_LEMMA]
      (MATCH_MP RING_HOMOMORPHISM_POW th)))) THEN
  SUBGOAL_THEN
   `!i. i IN monomial_vars(k:V->num)
        ==> poly_sub (abc_witt_wp r s)
              (poly_const (abc_witt_wp r s) (abc_split_base_pow r p s i))
              (poly_var (abc_witt_wp r s) i) IN
            ring_carrier(abc_split_mixed_on (r:A ring) s vs)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    REWRITE_TAC[abc_split_mixed_on] THEN
    ABBREV_TAC `Rv = poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s}`
    THEN
    SUBGOAL_THEN
     `poly_sub (abc_witt_wp r s)
        (poly_const (abc_witt_wp r s) (abc_split_base_pow r p s i))
        (poly_var (abc_witt_wp r s) i) =
      ring_sub (poly_ring Rv vs)
        (poly_const Rv (abc_split_base_pow (r:A ring) p s i))
        (poly_var Rv (i:V))`
    SUBST1_TAC THENL
     [EXPAND_TAC "Rv" THEN
      REWRITE_TAC[POLY_RING_CLAUSES; abc_witt_wp; poly_sub; poly_const;
                  poly_var];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[POLY_CONST; POLY_VAR] THEN
    EXPAND_TAC "Rv" THEN REWRITE_TAC[abc_split_base_pow;
      GSYM(ISPECL [`r:A ring`; `{v:V#num | FST v IN vs /\ SND v < s}`]
      RING_POW_POLY_RING)] THEN
    ASM_SMT_TAC[RING_POW; POLY_VAR];
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW]]);;

let ABC_SPLIT_ENCODE_REARRANGE_LEMMA = prove
 (`!(R:B ring) x y w D.
        x IN ring_carrier R /\ y IN ring_carrier R /\ w IN ring_carrier R /\
        D IN ring_carrier R
        ==> ring_mul R x (ring_mul R (ring_mul R y w) D) =
            ring_mul R y (ring_mul R (ring_mul R x w) D)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_SPLIT_ENCODED_TERM = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td m w g.
        field r /\ prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        m IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        h IN ring_carrier(poly_ring r vs) /\
        g IN ring_carrier(poly_ring r vs) /\
        d < abc_split_p p s * (&J + &1) /\
        abc_witt_deg r (abc_witt_wt p) w m /\
        w + abc_split_p p s * (&2 * &J) <= wd /\
        poly_deg r g <= td /\
        (!k. FINITE(monomial_vars k) /\ monomial_deg k <= 2 * J
             ==> ring_divides (poly_ring r vs) h
                   (tr_mv_polynomial_hasse r k (poly_mul r h g)))
        ==> abc_split_encoded p s r vs d J h wd td
              (poly_const (abc_witt_wp r s)
                 (poly_mul r m
                    (poly_extend (r,abc_witt_wp r s) (poly_const r)
                       (abc_split_base_pow r p s) (poly_mul r h g))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_CARRIER_LEMMA) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i:V. abc_split_base_pow (r:A ring) p s i IN
           ring_carrier(abc_witt_wp r s)) /\
    poly_mul r h g IN ring_carrier(poly_ring (r:A ring) (vs:V->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_SPLIT_BASE_POW_WP_LEMMA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. tr_mv_polynomial_hasse (r:A ring) k (poly_mul r h g) IN
        ring_carrier(poly_ring r (vs:V->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_MV_POLYNOMIAL_HASSE_IN_POLY_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `(:V)`]
                RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m:(V#num->num)->A`;
    `poly_extend (r,abc_witt_wp r s) (poly_const r)
       (abc_split_base_pow (r:A ring) p s) (poly_mul r h g:(V->num)->A)`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[POLY_EXTEND; ABC_SPLIT_WP_OPS_LEMMA; ABC_SPLIT_TAYLOR;
               GSYM abc_split_mixed] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[ABC_SPLIT_ENCODE_HASSE_SUPPORT_LEMMA; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!k. ~(tr_mv_polynomial_hasse r k (poly_mul r h g) = poly_0 r)
        ==> FINITE(monomial_vars k) /\
            abc_split_disp r s (abc_split_base_pow r p s) k IN
            ring_carrier(abc_split_mixed_on (r:A ring) s (vs:V->bool)) /\
            abc_split_disp r s (abc_split_base_pow r p s) k IN
            ring_carrier(abc_split_mixed r s)`
  (LABEL_TAC "kfacts") THENL
   [ASM_SMT_TAC[ABC_SPLIT_ENCODE_HASSE_VARS_LEMMA;
     ABC_SPLIT_ENCODE_DISP_MIXED_ON_LEMMA; abc_split_displacement];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ABC_SPLIT_ENCODED_SUM THEN
  ASM_SIMP_TAC[ABC_SPLIT_ENCODE_HASSE_SUPPORT_LEMMA; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM ABC_SPLIT_MIXED_OPS_LEMMA] THEN
  X_GEN_TAC `k:V->num` THEN DISCH_TAC THEN
  REMOVE_THEN "kfacts" (fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `monomial_deg(k:V->num) <= 2 * J` THENL
   [SUBGOAL_THEN
     `ring_divides (poly_ring r vs) (h:(V->num)->A)
        (tr_mv_polynomial_hasse r k (poly_mul r h g))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_divides; CONJUNCT2 POLY_RING_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(V->num)->A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:(V->num)->A`; `q:(V->num)->A`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (SPEC_ALL ABC_SPLIT_ORDINARY_HOM_LEMMA))) THEN
    ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; CONJUNCT2 POLY_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[abc_split_encoded] THEN
    EXISTS_TAC
     `poly_mul (abc_witt_wp r s)
        (poly_mul (abc_witt_wp r s)
           (poly_const (abc_witt_wp r s) (m:(V#num->num)->A))
           (abc_split_ordinary r (q:(V->num)->A)))
        (abc_split_disp r s (abc_split_base_pow (r:A ring) p s) k)` THEN
    ASM_SIMP_TAC[ABC_SPLIT_ENCODE_MIXED_ON_MUL_LEMMA] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABC_SPLIT_WITT_DEG_MONO THEN
      EXISTS_TAC `(w + &0) + abc_split_p p s * &(monomial_deg(k:V->num))` THEN
      ASM_SIMP_TAC[ABC_SPLIT_WITT_DEG_MUL; ABC_SPLIT_WITT_DEG_C;
                   ABC_SPLIT_WITT_DEG_ORDINARY;
                   REWRITE_RULE[abc_split_displacement]
                     ABC_SPLIT_DEGREE_DISPLACEMENT] THEN
      MATCH_MP_TAC(REAL_ARITH
       `w + P * &2 * &J <= wd /\ P * x <= P * &2 * &J
        ==> (w + &0) + P * x <= wd`) THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; ABC_SPLIT_P_NONNEG; REAL_OF_NUM_MUL;
                   REAL_OF_NUM_LE];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `(0 + poly_deg r (q:(V->num)->A)) + monomial_deg(k:V->num)`
      THEN ASM_SMT_TAC[ABC_SPLIT_MIXED_DEG_MUL_LEMMA; POLY_DEG_CONST;
        ABC_SPLIT_TOTAL_DEGREE_ORDINARY; ABC_SPLIT_TOTAL_DEGREE_DISP;
        ABC_SPLIT_TOTAL_DEGREE_HASSE_QUOT;
        FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SMT_TAC[ABC_SPLIT_MIXED_OPS_LEMMA; ABC_SPLIT_ENCODE_REARRANGE_LEMMA;
        ABC_SPLIT_RECT_REFL; ABC_SPLIT_ENCODE_OS_IN_LEMMA]];
    ASM_SMT_TAC[ABC_SPLIT_ENCODED_OF_RECT_ZERO;
      ABC_SPLIT_ENCODE_SHIFT_MUL_ZERO_LEMMA; abc_split_displacement;
      ABC_SPLIT_RECT_DISPLACEMENT]]);;

(* ------------------------------------------------------------------------- *)
(* A prescribed factor on base powers times a residual.                      *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_ENCODE_AS_SUM_LEMMA = prove
 (`!(r:A ring) (t:K->bool) q.
        q IN ring_carrier(poly_ring r t)
        ==> q = ring_sum (poly_ring r t) {n | ~(q n = ring_0 r)}
                  (\n. tr_mv_polynomial_monomial r n (q n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[RING_CARRIER_POLY_RING; IN_ELIM_THM]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_SUM o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; monomial];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:K->num` THEN
  REWRITE_TAC[tr_mv_polynomial_monomial] THEN
  SUBGOAL_THEN
   `(\n. if m = n then (q:(K->num)->A) n else ring_0 r) =
    (\n. if n = m then q m else ring_0 r)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(q:(K->num)->A) m = ring_0 r` THEN ASM_REWRITE_TAC[]);;

let ABC_SPLIT_ENCODED_RESIDUAL = prove
 (`!p s (r:A ring) (vs:V->bool) d J (h:(V->num)->A) wd td M E a R.
        field r /\ prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        FINITE vs /\
        R IN ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) /\
        h IN ring_carrier(poly_ring r vs) /\
        a IN ring_carrier(poly_ring r vs) /\
        d < abc_split_p p s * (&J + &1) /\
        abc_witt_deg r (abc_witt_wt p) (M * abc_split_p p s) R /\
        abc_witt_deg r (abc_witt_energy p) E R /\
        &(poly_deg r a) + M <= &td /\
        E + &(CARD vs) * abc_split_p p s + abc_split_p p s * (&2 * &J) <= wd /\
        (!q k. q IN ring_carrier(poly_ring r vs) /\ FINITE(monomial_vars k) /\
               monomial_deg k <= 2 * J
               ==> ring_divides (poly_ring r vs) h
                     (tr_mv_polynomial_hasse r k
                        (poly_mul r (poly_mul r h a) q)))
        ==> abc_split_encoded p s r vs d J h wd td
              (poly_const (abc_witt_wp r s)
                 (poly_mul r
                    (poly_extend (r,abc_witt_wp r s) (poly_const r)
                       (abc_split_base_pow r p s) (poly_mul r h a))
                    R))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_witt_deg; abc_witt_on_supp] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_MIXED_CARRIER_LEMMA) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(vs:V->bool) CROSS {j | j < s} = {v:V#num | FST v IN vs /\ SND v < s}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {v:V#num | FST v IN vs /\ SND v < s}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`vs:V->bool`; `{j:num | j < s}`] FINITE_CROSS) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `(R:(V#num->num)->A) IN
    ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`) THEN
  REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; monomial] THEN
  STRIP_TAC THEN ABBREV_TAC
   `X = poly_extend (r,abc_witt_wp r s) (poly_const r)
          (abc_split_base_pow (r:A ring) p s) (poly_mul r h a:(V->num)->A)`
  THEN
  SUBGOAL_THEN `(X:(V#num->num)->A) IN ring_carrier(abc_witt_wp r s)`
  ASSUME_TAC THENL [EXPAND_TAC "X" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  MP_TAC(ISPEC `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring` RING_MUL) THEN
  REWRITE_TAC[ABC_SPLIT_WP_OPS_LEMMA] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{v:V#num | SND v < s}`; `R:(V#num->num)->A`]
                ABC_SPLIT_ENCODE_AS_SUM_LEMMA) THEN
  ASM_SIMP_TAC[GSYM abc_witt_wp] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN
   `!n. ~((R:(V#num->num)->A) n = ring_0 r)
        ==> FINITE(monomial_vars n) /\
            monomial_vars n SUBSET {v:V#num | FST v IN vs /\ SND v < s} /\
            tr_mv_polynomial_monomial r n (R n) IN
            ring_carrier(abc_witt_wp r s)`
  (LABEL_TAC "nfacts") THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand)
     (REWRITE_RULE[ABC_SPLIT_WP_OPS_LEMMA]
       (ISPEC `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`
              RING_SUM_LMUL)) o rand o rand o snd) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `(:V)`]
               RING_HOMOMORPHISM_POLY_CONST)) o rand o snd) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GSYM abc_split_mixed] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABC_SPLIT_ENCODED_SUM THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `n:V#num->num` THEN DISCH_TAC THEN
  REMOVE_THEN "nfacts" (fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[abc_split_mixed; POLY_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:V->bool`; `{j:num | j < s}`; `0`;
                 `p EXP (s - 1)`; `abc_witt_wt p:V#num->real`;
                 `abc_witt_energy p:V#num->real`; `n:V#num->num`;
                 `(R:(V#num->num)->A) n`] ABC_SPLIT_FACTOR_BASE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; LT_NZ; EXP_EQ_0; PRIME_IMP_NZ;
               abc_witt_wt; abc_witt_energy; REAL_POW_LE; REAL_POS; real_pow;
               REAL_MUL_LZERO] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:V->num` (X_CHOOSE_THEN `rr:V#num->num`
   (STRIP_ASSUME_TAC o REWRITE_RULE[GSYM REAL_OF_NUM_POW; GSYM abc_split_p])))
  THEN
  ASM_REWRITE_TAC[GSYM abc_split_base_pow; ETA_AX] THEN
  SUBGOAL_THEN
   `tr_mv_polynomial_monomial r (d0:V->num) (ring_1 r) IN
    ring_carrier(poly_ring (r:A ring) vs) /\
    tr_mv_polynomial_monomial r (rr:V#num->num) ((R:(V#num->num)->A) n) IN
    ring_carrier(poly_ring r {v:V#num | FST v IN vs /\ SND v < s})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1; FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (r:A ring,abc_witt_wp r s)
      (poly_const r:A->(V#num->num)->A) /\
    ring_homomorphism (abc_witt_wp (r:A ring) s,poly_ring r (:V#num))
      (I:((V#num->num)->A)->((V#num->num)->A))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[abc_witt_wp; RING_HOMOMORPHISM_POLY_CONST] THEN
    MATCH_MP_TAC POLY_RING_HOMOMORPHISM_I THEN REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
    `poly_ring (r:A ring) (:V#num)`;
    `poly_const (r:A ring):A->(V#num->num)->A`; `(:V)`;
    `abc_split_base_pow (r:A ring) p s:V->(V#num->num)->A`;
    `I:((V#num->num)->A)->((V#num->num)->A)`;
    `tr_mv_polynomial_monomial r (d0:V->num) (ring_1 (r:A ring))`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; ABC_SPLIT_BASE_POW_WP_LEMMA;
               I_THM; I_O_ID; GSYM RING_POLYNOMIAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (REWRITE_RULE[ABC_SPLIT_WP_OPS_LEMMA]
       (ISPEC `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`
              TR_MV_HASSE_RING_LEMMA)) o rand o rand o snd) THEN
  ASM_SIMP_TAC[POLY_EXTEND] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `(:V)`;
    `poly_const (r:A ring):A->(V#num->num)->A`;
    `abc_split_base_pow (r:A ring) p s:V->(V#num->num)->A`]
   RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_SIMP_TAC[ABC_SPLIT_BASE_POW_WP_LEMMA] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_mul r (h:(V->num)->A) a`;
    `tr_mv_polynomial_monomial r (d0:V->num) (ring_1 (r:A ring))`] o
   MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; CONJUNCT2 POLY_RING_CLAUSES;
               ABC_SPLIT_WP_OPS_LEMMA] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `poly_mul r (poly_mul r h a)
      (tr_mv_polynomial_monomial r (d0:V->num) (ring_1 r)) =
    poly_mul (r:A ring) h
      (poly_mul r a (tr_mv_polynomial_monomial r d0 (ring_1 r)))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_SPLIT_ENCODED_TERM THEN
  EXISTS_TAC `E + &(CARD(vs:V->bool)) * abc_split_p p s` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `abc_witt_weight (abc_witt_energy p) (n:V#num->num) <= E /\
    abc_witt_weight (abc_witt_wt p) (n:V#num->num) <= M * abc_split_p p s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_WITT_DEG_MONOMIAL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`r:A ring`; `a:(V->num)->A`;
      `tr_mv_polynomial_monomial r (d0:V->num) (ring_1 (r:A ring))`]
     POLY_DEG_MUL_LE) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `poly_deg r (tr_mv_polynomial_monomial r (d0:V->num) (ring_1 (r:A ring)))
      <= monomial_deg d0 /\
      &(monomial_deg d0) <= M`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[POLY_DEG_LE; tr_mv_polynomial_monomial];
        MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN
        ASM_SMT_TAC[ABC_SPLIT_P_POS]];
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;
