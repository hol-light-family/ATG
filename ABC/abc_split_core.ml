(* ========================================================================= *)
(* Two sets of variables. One Witt variable and one ordinary variable t per  *)
(* input coordinate: mixed polynomials are polynomials in the ordinary       *)
(* variables with coefficients scalar polynomials on Witt vectors. An        *)
(* ordinary polynomial is regarded as independent of the Witt variables;     *)
(* translation of the ordinary variables; the degree bound in the Witt       *)
(* variables and the rectangular truncation (product jets on the Witt side   *)
(* at z, coefficients of ordinary degree at most J).                         *)
(*                                                                           *)
(*   abc_split_mixed r s             the ring of the mixed polynomials       *)
(*   abc_split_mixed_on r s vs       the same for a set vs of variables      *)
(*   abc_split_ordinary r f          an ordinary polynomial f as a mixed one *)
(*   abc_split_ord_shift r s x f     translation of the ordinary variables   *)
(*   abc_split_witt_deg r p d f      the degree bound in the Witt variables  *)
(*   abc_split_rect p s r z d J f g  the rectangular truncation              *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_witt_defs.ml and                         *)
(* Tensor/tr_shared_mv_polynomial_hasse.ml).                                 *)
(* - The coefficients lie in a ring r:A ring. The ordinary variables have    *)
(*   type V and the Witt slot variables V#num. The scalar polynomials on     *)
(*   Witt vectors are the ring abc_witt_wp r s; the mixed polynomials are    *)
(*   the ring abc_split_mixed r s = poly_ring (abc_witt_wp r s) (:V) of the  *)
(*   polynomials f:(V->num)->(V#num->num)->A in the ordinary variables with  *)
(*   coefficients in abc_witt_wp r s (a statement about a mixed polynomial f *)
(*   assumes f IN ring_carrier(abc_split_mixed r s)). The coefficient of f   *)
(*   at m is f m; constants, variables, monomials and translation of mixed   *)
(*   polynomials are poly_const, poly_var, tr_mv_polynomial_monomial and     *)
(*   tr_mv_polynomial_translate over the coefficient ring abc_witt_wp r s;   *)
(*   the constants of abc_witt_wp r s are poly_const r.                      *)
(* - abc_split_mixed_on r s vs is the ring of the polynomials in the         *)
(*   ordinary variables of vs with coefficients in the polynomials of the    *)
(*   slot variables (i,j) with i IN vs and j < s: the mixed polynomials when *)
(*   the variables are those of a set vs (as for the certificates of         *)
(*   ABC/abc_certificate.ml). Only its carrier is used (a subset of that of  *)
(*   abc_split_mixed r s, ABC_SPLIT_MIXED_ON_SUBSET); the ring operations    *)
(*   are those of abc_split_mixed r s.                                       *)
(* - abc_split_ordinary r is the map f |-> (\m. poly_const r (f m)), a ring  *)
(*   homomorphism from poly_ring r (:V) to abc_split_mixed r s; it does not  *)
(*   depend on s. abc_split_ord_shift r s x is the translation by the        *)
(*   constants poly_const r (x i), for x:V->A (values in the carrier of r    *)
(*   where needed).                                                          *)
(* - abc_split_witt_deg r p d f: every coefficient f m satisfies             *)
(*   abc_witt_deg r (abc_witt_wt p) d. abc_split_rect p s r z d J f g: for   *)
(*   every multi-index m of finite support with monomial_deg m <= J,         *)
(*   abc_witt_jet p s r z d (f m) (g m); the Witt point z is z:V->num->A (as *)
(*   in ABC/abc_witt_defs.ml). The definition of abc_split_rect does not     *)
(*   assume prime p: it is a hypothesis of the lemmas that need it.          *)
(* - The total degree is poly_deg (of r, or of abc_witt_wp r s for mixed     *)
(*   polynomials).                                                           *)
(* - Proofs: auxiliary lemmas ABC_SPLIT_ORDINARY_HOM_LEMMA, _CONST_LEMMA,    *)
(*   _VAR_LEMMA (abc_split_ordinary is a ring homomorphism and its values at *)
(*   constants and variables) and ABC_SPLIT_ORD_SHIFT_HOM_LEMMA, _C_LEMMA,   *)
(*   _X_LEMMA (the same for abc_split_ord_shift, stated before their use in  *)
(*   ABC_SPLIT_ORDINARY_TRANSLATE). For the side conditions of the files     *)
(*   that use the mixed rings: ABC_SPLIT_MIXED_OPS_LEMMA (the operations of  *)
(*   abc_split_mixed r s are those of abc_witt_wp r s), _ON_HOM_LEMMA (the   *)
(*   identity is a ring homomorphism from abc_split_mixed_on r s vs to       *)
(*   abc_split_mixed r s), _CARRIER_LEMMA (membership in the carriers of the *)
(*   rings in use, in the form the simplifier applies once its conjuncts are *)
(*   assumed) and _DEG_MUL_LEMMA (total degree of a product).                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_defs.ml";;
needs "Tensor/tr_shared_mv_polynomial_hasse.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Mixed polynomials, ordinary polynomials, translation.                     *)
(* ------------------------------------------------------------------------- *)

let abc_split_mixed = new_definition
 `abc_split_mixed (r:A ring) (s:num) =
    poly_ring (abc_witt_wp r s:((V#num->num)->A)ring) (:V)`;;

let abc_split_mixed_on = new_definition
 `abc_split_mixed_on (r:A ring) (s:num) (vs:V->bool) =
    poly_ring (poly_ring r {v:V#num | FST v IN vs /\ SND v < s}) vs`;;

let ABC_SPLIT_MIXED_ON_SUBSET = prove
 (`!(r:A ring) s (vs:V->bool).
        ring_carrier(abc_split_mixed_on r s vs) SUBSET
        ring_carrier(abc_split_mixed r s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_split_mixed_on; abc_split_mixed; abc_witt_wp] THEN
  REWRITE_TAC[SUBSET; IN_POLY_RING_CARRIER; ring_polynomial;
              ring_powerseries; POLY_RING_CLAUSES; poly_vars; IN_UNIV] THEN
  ASM_SMT_TAC[]);;

let abc_split_ordinary = new_definition
 `abc_split_ordinary (r:A ring) (f:(V->num)->A) =
    \m:V->num. (poly_const r (f m):(V#num->num)->A)`;;

let abc_split_ord_shift = new_definition
 `abc_split_ord_shift (r:A ring) (s:num) (x:V->A)
                      (f:(V->num)->(V#num->num)->A) =
    tr_mv_polynomial_translate (abc_witt_wp r s)
      (\i. (poly_const r (x i):(V#num->num)->A)) f`;;

(* ------------------------------------------------------------------------- *)
(* Degree in the Witt variables and rectangular truncation.                  *)
(* ------------------------------------------------------------------------- *)

let abc_split_witt_deg = new_definition
 `abc_split_witt_deg (r:A ring) (p:num) (d:real)
                     (f:(V->num)->(V#num->num)->A) <=>
    !m. abc_witt_deg r (abc_witt_wt p) d (f m)`;;

let abc_split_rect = new_definition
 `abc_split_rect (p:num) (s:num) (r:A ring) (z:V->num->A) (d:real) (J:num)
                 (f:(V->num)->(V#num->num)->A) g <=>
    !m. FINITE(monomial_vars m) /\ monomial_deg m <= J
        ==> abc_witt_jet p s r z d (f m) (g m)`;;

(* ------------------------------------------------------------------------- *)
(* Basic identities.                                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_COEFF_ORDINARY = prove
 (`!(r:A ring) (f:(V->num)->A) m.
        abc_split_ordinary r f m = (poly_const r (f m):(V#num->num)->A)`,
  REWRITE_TAC[abc_split_ordinary]);;

let ABC_SPLIT_ORDINARY_MONOMIAL = prove
 (`!(r:A ring) (s:num) (m:V->num) a.
        abc_split_ordinary r (tr_mv_polynomial_monomial r m a) =
        tr_mv_polynomial_monomial (abc_witt_wp r s) m
          (poly_const r a:(V#num->num)->A)`,
  ASM_SMT_TAC[abc_split_ordinary; tr_mv_polynomial_monomial; FUN_EQ_THM;
    abc_witt_wp; POLY_RING_CLAUSES; poly_0]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: abc_split_ordinary and abc_split_ord_shift as ring      *)
(* homomorphisms, their values at constants and variables.                   *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_ORDINARY_HOM_LEMMA = prove
 (`!(r:A ring) s.
        ring_homomorphism (poly_ring r (:V),abc_split_mixed r s)
                          (abc_split_ordinary r:
                           ((V->num)->A)->(V->num)->(V#num->num)->A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_split_mixed] THEN
  SUBGOAL_THEN
   `abc_split_ordinary (r:A ring) =
    (\p:(V->num)->A. (poly_const r:A->(V#num->num)->A) o p)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; abc_split_ordinary; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN
  REWRITE_TAC[abc_witt_wp; RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_SPLIT_ORDINARY_CONST_LEMMA = prove
 (`!(r:A ring) s c.
        abc_split_ordinary r (poly_const r c:(V->num)->A) =
        poly_const (abc_witt_wp r s) (poly_const r c:(V#num->num)->A)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[abc_split_ordinary; abc_witt_wp] THEN
  ASM_CASES_TAC `m:V->num = monomial_1` THEN
  ASM_REWRITE_TAC[poly_const; poly_0; POLY_RING_CLAUSES]);;

let ABC_SPLIT_ORDINARY_VAR_LEMMA = prove
 (`!(r:A ring) s (i:V).
        abc_split_ordinary r (poly_var r i) = poly_var (abc_witt_wp r s) i`,
  ASM_SMT_TAC[FUN_EQ_THM; abc_split_ordinary; abc_witt_wp; POLY_RING_CLAUSES;
    poly_var; poly_0; poly_1]);;

let ABC_SPLIT_ORD_SHIFT_HOM_LEMMA = prove
 (`!(r:A ring) s (x:V->A).
        (!i. x i IN ring_carrier r)
        ==> ring_homomorphism (abc_split_mixed r s,abc_split_mixed r s)
                              (abc_split_ord_shift r s x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_split_ord_shift (r:A ring) s (x:V->A) =
    tr_mv_polynomial_translate (abc_witt_wp r s)
      (\i. (poly_const r (x i):(V#num->num)->A))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[abc_split_ord_shift];
    ALL_TAC] THEN
  ASM_SMT_TAC[abc_split_mixed; TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM;
    abc_witt_wp; POLY_CONST]);;

let ABC_SPLIT_ORD_SHIFT_C = prove
 (`!(r:A ring) (s:num) (x:V->A) f.
        f IN ring_carrier(abc_witt_wp r s) /\ (!i. x i IN ring_carrier r)
        ==> abc_split_ord_shift r s x (poly_const (abc_witt_wp r s) f) =
            poly_const (abc_witt_wp r s) f`,
  SIMP_TAC[abc_split_ord_shift; TR_MV_POLYNOMIAL_TRANSLATE_C]);;

let ABC_SPLIT_ORD_SHIFT_X = prove
 (`!(r:A ring) (s:num) (x:V->A) i.
        x i IN ring_carrier r
        ==> abc_split_ord_shift r s x (poly_var (abc_witt_wp r s) i) =
            poly_add (abc_witt_wp r s)
              (poly_const (abc_witt_wp r s)
                 (poly_const r (x i):(V#num->num)->A))
              (poly_var (abc_witt_wp r s) i)`,
  ASM_SMT_TAC[abc_split_ord_shift; TR_MV_POLYNOMIAL_TRANSLATE_X; abc_witt_wp;
    POLY_CONST]);;

let ABC_SPLIT_ORDINARY_TRANSLATE = prove
 (`!(r:A ring) (s:num) (f:(V->num)->A) x.
        ring_polynomial r f /\ (!i. x i IN ring_carrier r)
        ==> abc_split_ordinary r (tr_mv_polynomial_translate r x f) =
            abc_split_ord_shift r s x (abc_split_ordinary r f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
               `abc_split_mixed (r:A ring) s:((V->num)->(V#num->num)->A)ring`;
                 `(:V)`;
                 `\p:(V->num)->A.
                    abc_split_ordinary r (tr_mv_polynomial_translate r x p)`;
                 `\p:(V->num)->A.
                    abc_split_ord_shift r s x (abc_split_ordinary r p)`]
         POLY_RING_HOMOMORPHISM_UNIQUE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SMT_TAC[TR_MV_POLYNOMIAL_TRANSLATE_HOMOMORPHISM; ETA_AX;
        ABC_SPLIT_ORDINARY_HOM_LEMMA];
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SMT_TAC[ABC_SPLIT_ORDINARY_HOM_LEMMA; ABC_SPLIT_ORD_SHIFT_HOM_LEMMA;
        ETA_AX];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_C;
                   ABC_SPLIT_ORDINARY_CONST_LEMMA] THEN
      ASM_SIMP_TAC[ABC_SPLIT_ORD_SHIFT_C; abc_witt_wp; POLY_CONST];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[TR_MV_POLYNOMIAL_TRANSLATE_X; ABC_SPLIT_ORDINARY_VAR_LEMMA;
                   ABC_SPLIT_ORD_SHIFT_X] THEN
      MP_TAC(SPEC_ALL ABC_SPLIT_ORDINARY_HOM_LEMMA) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
      DISCH_THEN(MP_TAC o SPECL [`poly_const r ((x:V->A) i):(V->num)->A`;
                                 `poly_var r (i:V):(V->num)->A`]) THEN
      ASM_SMT_TAC[POLY_CONST; POLY_VAR; POLY_RING_CLAUSES;
        abc_split_mixed; ABC_SPLIT_ORDINARY_CONST_LEMMA;
        ABC_SPLIT_ORDINARY_VAR_LEMMA]];
    DISCH_THEN(MP_TAC o SPEC `f:(V->num)->A`) THEN
    ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]]);;

let ABC_SPLIT_TOTAL_DEGREE_ORDINARY = prove
 (`!(r:A ring) (s:num) (f:(V->num)->A).
        poly_deg (abc_witt_wp r s) (abc_split_ordinary r f) <= poly_deg r f`,
  ASM_SIMP_TAC[EQ_IMP_LE; poly_deg; abc_split_ordinary; abc_witt_wp;
    POLY_RING_CLAUSES; POLY_CONST_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The operations of the mixed ring and the carriers of the rings in use.    *)
(* ------------------------------------------------------------------------- *)

let ABC_SPLIT_MIXED_OPS_LEMMA = prove
 (`!(r:A ring) s (f:(V->num)->(V#num->num)->A) g.
        poly_add (abc_witt_wp r s) f g = ring_add (abc_split_mixed r s) f g /\
        poly_mul (abc_witt_wp r s) f g = ring_mul (abc_split_mixed r s) f g /\
        (!n. poly_pow (abc_witt_wp r s) f n =
             ring_pow (abc_split_mixed r s) f n) /\
        poly_0 (abc_witt_wp r s) =
        ring_0 (abc_split_mixed r s):(V->num)->(V#num->num)->A`,
  REWRITE_TAC[abc_split_mixed; POLY_RING_CLAUSES]);;

let ABC_SPLIT_MIXED_ON_HOM_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool).
        ring_homomorphism(abc_split_mixed_on r s vs,abc_split_mixed r s) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_split_mixed_on; abc_split_mixed] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(ISPEC
   `I:((V->num)->(V#num->num)->A)->((V->num)->(V#num->num)->A)` I_O_ID))] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `poly_ring (abc_witt_wp (r:A ring) s:((V#num->num)->A)ring) (vs:V->bool)`
  THEN SIMP_TAC[POLY_RING_HOMOMORPHISM_I; SUBSET_UNIV] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s}`;
    `abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
    `I:((V#num->num)->A)->((V#num->num)->A)`; `vs:V->bool`]
   RING_HOMOMORPHISM_POLY_RINGS) THEN
  REWRITE_TAC[I_O_ID; GSYM I_DEF] THEN ASM_SMT_TAC[abc_witt_wp;
    POLY_RING_HOMOMORPHISM_I]);;

let ABC_SPLIT_MIXED_CARRIER_LEMMA = prove
 (`!(r:A ring) s (vs:V->bool).
        poly_0 (abc_witt_wp r s) IN
        ring_carrier(abc_split_mixed r s:((V->num)->(V#num->num)->A)ring) /\
        (!q. q IN ring_carrier(poly_ring r vs) ==> ring_polynomial r q) /\
        (!f g. f IN ring_carrier(poly_ring r vs) /\
               g IN ring_carrier(poly_ring r vs)
               ==> poly_mul r f g IN ring_carrier(poly_ring r vs)) /\
        (!f g u. f IN ring_carrier(poly_ring r vs) /\
                 g IN ring_carrier(poly_ring r vs) /\
                 u IN ring_carrier(poly_ring r vs)
                 ==> poly_mul r f (poly_mul r g u) =
                     poly_mul r (poly_mul r f g) u) /\
        (!q:(V->num)->A.
             ring_polynomial r q
             ==> abc_split_ordinary r q IN
                 ring_carrier(abc_split_mixed r s)) /\
        (!q. q IN ring_carrier(poly_ring r vs)
             ==> abc_split_ordinary r q IN
                 ring_carrier(abc_split_mixed r s) /\
                 abc_split_ordinary r q IN
                 ring_carrier(abc_split_mixed_on r s vs)) /\
        (!m. m IN ring_carrier
                   (poly_ring r {v:V#num | FST v IN vs /\ SND v < s})
             ==> m IN ring_carrier(abc_witt_wp r s) /\
                 poly_const (abc_witt_wp r s) m IN
                 ring_carrier(abc_split_mixed r s) /\
                 poly_const (abc_witt_wp r s) m IN
                 ring_carrier(abc_split_mixed_on r s vs)) /\
        (!f. f IN ring_carrier(abc_split_mixed_on r s vs)
             ==> f IN ring_carrier(abc_split_mixed r s)) /\
        (!(f:(V->num)->(V#num->num)->A) g.
               f IN ring_carrier(abc_split_mixed r s) /\
               g IN ring_carrier(abc_split_mixed r s)
               ==> poly_mul (abc_witt_wp r s) f g IN
                   ring_carrier(abc_split_mixed r s))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(abc_split_mixed_on r s (vs:V->bool))
        ==> f IN ring_carrier(abc_split_mixed (r:A ring) s)`
  ASSUME_TAC THENL
   [MESON_TAC[ABC_SPLIT_MIXED_ON_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_SPLIT_MIXED_OPS_LEMMA; RING_0; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[RING_POLYNOMIAL; POLY_RING_MONO; SUBSET_UNIV];
    ASM_SMT_TAC[RING_MUL; POLY_RING_CLAUSES];
    ASM_SMT_TAC[RING_MUL_ASSOC; POLY_RING_CLAUSES];
    MP_TAC(SPEC_ALL ABC_SPLIT_ORDINARY_HOM_LEMMA) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_POLYNOMIAL];
    X_GEN_TAC `q:(V->num)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN
    ASM_SIMP_TAC[abc_split_mixed_on] THEN
    SUBGOAL_THEN `abc_split_ordinary (r:A ring) (q:(V->num)->A) =
                  (\p. (poly_const r:A->(V#num->num)->A) o p) q`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; abc_split_ordinary; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s}`;
                   `poly_const (r:A ring):A->(V#num->num)->A`; `vs:V->bool`]
                  RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE];
    X_GEN_TAC `m:(V#num->num)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ r /\ (r ==> p) ==> q /\ p /\ r`) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[abc_witt_wp] THEN ASM_SMT_TAC[POLY_RING_MONO];
      REWRITE_TAC[abc_split_mixed_on] THEN
      SUBGOAL_THEN
       `poly_const (abc_witt_wp r s) (m:(V#num->num)->A) =
        poly_const (poly_ring (r:A ring) {v:V#num | FST v IN vs /\ SND v < s})
          m:(V->num)->(V#num->num)->A`
      SUBST1_TAC THENL
       [REWRITE_TAC[poly_const; abc_witt_wp; POLY_RING_CLAUSES];
        ASM_REWRITE_TAC[POLY_CONST]]]]);;

let ABC_SPLIT_MIXED_DEG_MUL_LEMMA = prove
 (`!(r:A ring) s (f:(V->num)->(V#num->num)->A) g a b.
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        poly_deg (abc_witt_wp r s) f <= a /\ poly_deg (abc_witt_wp r s) g <= b
        ==> poly_deg (abc_witt_wp r s) (poly_mul (abc_witt_wp r s) f g) <=
            a + b`,
  ASM_SMT_TAC[POLY_DEG_MUL_LE; RING_POLYNOMIAL; abc_split_mixed]);;
