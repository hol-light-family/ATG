(* ========================================================================= *)
(* Sign changes of the variables: the reflection of a polynomial (some       *)
(* variables replaced by their negatives) does not change the price of an    *)
(* integral polynomial tensor at a good price; hence the product formula for *)
(* a polynomial tensor follows from an archimedean bound on the geometric    *)
(* mean of its l1 norms over finitely many sign copies of the torus          *)
(* (beal_gauss_sign_arch).                                                   *)
(*                                                                           *)
(*   beal_gauss_signed r s z           the point z with the sign changed at  *)
(*                                     the variables j with s j              *)
(*   beal_gauss_reflect ka nu s        the reflection of polynomials         *)
(*   BEAL_GAUSS_REFLECT_EVAL, _TWICE, _INT, _NE, _LE, _EQ                    *)
(*                                     the laws of the reflection            *)
(*   beal_gauss_sign_arch k ka nu X J i P r M sn                             *)
(*                                     the archimedean hypothesis with sign  *)
(*                                     copies                                *)
(*   BEAL_GAUSS_CORE_PF_SIGN           the product formula from it           *)
(*                                                                           *)
(* Encoding (polynomials, polynomial tensors, beal_gauss_anorm,              *)
(* beal_gauss_poly_arch, beal_gauss_poly as in Beal/beal_gauss_arch.ml and   *)
(* Beal/beal_gauss_coefficients.ml).                                         *)
(* - beal_gauss_signed: the ring r:R ring is an argument and the negation is *)
(*   ring_neg r; the signs are s:V->bool. At the complex numbers it is the   *)
(*   function written out in beal_gauss_trial_arch                           *)
(*   (BEAL_GAUSS_SIGNED_COMPLEX).                                            *)
(* - beal_gauss_reflect ka nu s is poly_extend (ka,poly_ring ka nu)          *)
(*   (poly_const ka) (the signed variables), a ring homomorphism of          *)
(*   poly_ring ka nu into itself (BEAL_GAUSS_REFLECT); it needs the set nu   *)
(*   of the variables.                                                       *)
(* - The reflection of a polynomial tensor P is                              *)
(*   \x. beal_gauss_reflect ka nu s (P x); that P is not zero is existential *)
(*   on the format (or on the set X).                                        *)
(* - beal_gauss_sign_arch: as beal_gauss_poly_arch, with the index set of    *)
(*   the sign copies a set J:Q->bool of any type (argument after X); r and M *)
(*   are evaluated at RESTRICTION (ring_carrier k) (\x. sg (i x)); the       *)
(*   condition on z is on the variables of nu; the number of copies is       *)
(*   CARD J; the signs are sn (sign is a constant of HOL).                   *)
(* - BEAL_GAUSS_REFLECT_LE, _REFLECT_EQ, BEAL_GAUSS_CORE_PF_SIGN: the        *)
(*   variables are a finite set nu:idx->bool (they use beal_gauss_good,      *)
(*   BEAL_GAUSS_DOMINATES_EVAL, BEAL_GAUSS_CORE_PF_POLY).                    *)
(* - BEAL_GAUSS_REFLECT_TWICE is stated for one polynomial.                  *)
(*   BEAL_GAUSS_REFLECT_EVAL, _TWICE, _NE have no field hypothesis.          *)
(* - The typing is explicit: ring homomorphisms, polynomials of              *)
(*   poly_ring ka nu, points with values in the carrier on nu, FINITE nu,    *)
(*   FINITE J, ~(J = {}), the system, its core, the parameters.              *)
(* Inputs: Beal/beal_gauss_polynomial_formula.ml                             *)
(* (beal_gauss_polynomial_formula, beal_gauss_params,                        *)
(* beal_gauss_system_poly_prof, BEAL_GAUSS_CORE_PF_POLY,                     *)
(* BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER, BEAL_GAUSS_CORE_BOUNDED_POLY;     *)
(* through it Beal/beal_gauss_arch.ml: BEAL_GAUSS_ANORM_TPI,                 *)
(* beal_gauss_poly_arch, Beal/beal_gauss_coefficients.ml: beal_gauss_poly,   *)
(* BEAL_GAUSS_DOMINATES_EVAL, and Beal/beal_gauss_lift.ml:                   *)
(* BEAL_GAUSS_EVAL_NE); Tensor/rh_price_basic.ml (RH_FLEX_PRICE_REAL_TPI)    *)
(* through the prelude.                                                      *)
(* Lemmas of the proofs, prefix BEAL_GAUSS_SIGN_: _REFLECT_C, _SIGNED_X,     *)
(* _REFLECT_X (the reflection on constants and variables); _REAL_CONGR,      *)
(* _PM_FLEX; _POLY_REFLECT (the price of the reflected tensor is the price   *)
(* at the signed variables); _TPI_INT, _TPI_NE, _TPI_ARCH, _TPI_POLY (the    *)
(* tensor product of the reflections over the sign copies is integral, not   *)
(* zero, has the archimedean bound of beal_gauss_sign_arch and CARD J times  *)
(* the price: the steps of BEAL_GAUSS_CORE_PF_SIGN).                         *)
(* On the proofs: BEAL_GAUSS_REFLECT_EVAL and _TWICE by the uniqueness of    *)
(* ring homomorphisms out of a polynomial ring (POLY_EXTEND_UNIQUE); _INT    *)
(* from POLY_EXTEND_IN_SUBRING.                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_polynomial_formula.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sign changes and the reflection of polynomials.                           *)
(* ------------------------------------------------------------------------- *)

(* Sign changes (the ring gives the negation) *)
let beal_gauss_signed = new_definition
 `beal_gauss_signed (r:R ring) (s:V->bool) (z:V->R) =
    \j. if s j then ring_neg r (z j) else z j`;;

(* beal_gauss_signed at the complex numbers: the function of                 *)
(* beal_gauss_trial_arch                                                     *)
let BEAL_GAUSS_SIGNED_COMPLEX = prove
 (`!(s:V->bool) z.
        beal_gauss_signed complex_ring s z =
        \v. if s v then --(z v) else z v`,
  REWRITE_TAC[beal_gauss_signed; COMPLEX_RING_CLAUSES]);;

(* The reflection: the substitution of the signed variables *)
let beal_gauss_reflect = new_definition
 `beal_gauss_reflect (ka:A ring) (nu:V->bool) (s:V->bool) =
    poly_extend (ka,poly_ring ka nu) (poly_const ka)
                (beal_gauss_signed (poly_ring ka nu) s (poly_var ka))`;;

(* The reflection is a ring homomorphism of the polynomial ring into itself  *)
let BEAL_GAUSS_REFLECT = prove
 (`!(ka:A ring) (nu:V->bool) s.
        ring_homomorphism (poly_ring ka nu,poly_ring ka nu)
                          (beal_gauss_reflect ka nu s)`,
  ASM_SMT_TAC[beal_gauss_reflect; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; beal_gauss_signed; RING_NEG; POLY_VAR]);;

(* The reflection fixes constants and maps a variable to the signed variable *)
let BEAL_GAUSS_SIGN_REFLECT_C = prove
 (`!(ka:A ring) (nu:V->bool) s c.
        c IN ring_carrier ka
        ==> beal_gauss_reflect ka nu s (poly_const ka c) = poly_const ka c`,
  ASM_SIMP_TAC[beal_gauss_reflect; POLY_EXTEND_CONST;
    RING_HOMOMORPHISM_POLY_CONST]);;

let BEAL_GAUSS_SIGN_SIGNED_X = prove
 (`!(ka:A ring) (nu:V->bool) s j.
        j IN nu
        ==> beal_gauss_signed (poly_ring ka nu) s (poly_var ka) j IN
            ring_carrier (poly_ring ka nu)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_signed] THEN
  ASM_SMT_TAC[RING_NEG; POLY_VAR]);;

let BEAL_GAUSS_SIGN_REFLECT_X = prove
 (`!(ka:A ring) (nu:V->bool) s j.
        j IN nu
        ==> beal_gauss_reflect ka nu s (poly_var ka j) =
            beal_gauss_signed (poly_ring ka nu) s (poly_var ka) j`,
  ASM_SMT_TAC[beal_gauss_reflect; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
    BEAL_GAUSS_SIGN_SIGNED_X]);;

let BEAL_GAUSS_REFLECT_EVAL = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) s e z f.
        ring_homomorphism (ka,kb) e /\
        (!j. j IN nu ==> z j IN ring_carrier kb) /\
        f IN ring_carrier (poly_ring ka nu)
        ==> poly_extend (ka,kb) e z (beal_gauss_reflect ka nu s f) =
            poly_extend (ka,kb) e (beal_gauss_signed kb s z) f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC POLY_EXTEND_UNIQUE THEN EXISTS_TAC `nu:V->bool` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring ka nu,kb)
      (poly_extend (ka,kb) (e:A->B) (z:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`poly_ring (ka:A ring) (nu:V->bool)`; `poly_ring (ka:A ring) (nu:V->bool)`;
      `kb:B ring`; `beal_gauss_reflect (ka:A ring) (nu:V->bool) s`;
      `poly_extend (ka,kb) (e:A->B) (z:V->B)`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[BEAL_GAUSS_REFLECT; o_DEF];
    ASM_SMT_TAC[BEAL_GAUSS_SIGN_REFLECT_C; POLY_EXTEND_CONST];
    X_GEN_TAC `j:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_GAUSS_SIGN_REFLECT_X; beal_gauss_signed] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG;
      POLY_VAR; POLY_EXTEND_VAR]]);;

(* The reflection is an involution, for one polynomial *)
let BEAL_GAUSS_REFLECT_TWICE = prove
 (`!(ka:A ring) (nu:V->bool) s f.
        f IN ring_carrier (poly_ring ka nu)
        ==> beal_gauss_reflect ka nu s (beal_gauss_reflect ka nu s f) = f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `poly_ring (ka:A ring) (nu:V->bool)`; `nu:V->bool`;
    `poly_const (ka:A ring):A->(V->num)->A`;
    `poly_var (ka:A ring):V->(V->num)->A`;
    `\f. beal_gauss_reflect (ka:A ring) (nu:V->bool) s
           (beal_gauss_reflect ka nu s f)`;
    `f:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_SIMP_TAC[POLY_EXTEND_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; BEAL_GAUSS_REFLECT; o_DEF];
    SIMP_TAC[BEAL_GAUSS_SIGN_REFLECT_C];
    X_GEN_TAC `j:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[BEAL_GAUSS_SIGN_REFLECT_X; beal_gauss_signed] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[BEAL_GAUSS_SIGN_REFLECT_X] THEN
    MP_TAC(ISPECL
     [`poly_ring (ka:A ring) (nu:V->bool)`; `poly_ring (ka:A ring) (nu:V->bool)`;
      `beal_gauss_reflect (ka:A ring) (nu:V->bool) s`]
     RING_HOMOMORPHISM_NEG) THEN
    ASM_SIMP_TAC[BEAL_GAUSS_REFLECT; POLY_VAR; BEAL_GAUSS_SIGN_REFLECT_X;
      beal_gauss_signed; RING_NEG_NEG]]);;

let BEAL_GAUSS_REFLECT_INT = prove
 (`!(ka:A ring) (nu:V->bool) s f.
        field ka /\ f IN beal_gauss_int_poly ka nu
        ==> beal_gauss_reflect ka nu s f IN beal_gauss_int_poly ka nu`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [BEAL_GAUSS_MEM_INT_POLY]) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `nu:V->bool` o
    MATCH_MP BEAL_GAUSS_INT_POLY_SUBRING) THEN
  REWRITE_TAC[beal_gauss_reflect] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `poly_ring (ka:A ring) (nu:V->bool)`; `nu:V->bool`;
    `poly_const (ka:A ring):A->(V->num)->A`;
    `poly_const (ka:A ring):A->(V->num)->A`;
    `beal_gauss_signed (poly_ring (ka:A ring) (nu:V->bool)) s (poly_var ka)`;
    `\i. if i IN nu
         then beal_gauss_signed (poly_ring (ka:A ring) (nu:V->bool)) s
                (poly_var ka) (i:V)
         else poly_0 ka`;
    `f:(V->num)->A`] POLY_EXTEND_EQ) THEN
  ASM_SMT_TAC[BEAL_GAUSS_SIGN_SIGNED_X; POLY_EXTEND_IN_SUBRING;
    BEAL_GAUSS_INT_POLY_C; beal_gauss_signed; IN_SUBRING_NEG;
    BEAL_GAUSS_INT_POLY_X; IN_SUBRING_0; POLY_RING]);;

let BEAL_GAUSS_REFLECT_NE = prove
 (`!(ka:A ring) (nu:V->bool) s (X:idx->bool) P.
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN X /\ ~(P x = poly_0 ka))
        ==> ?x. x IN X /\ ~(beal_gauss_reflect ka nu s (P x) = poly_0 ka)`,
  ASM_SMT_TAC[BEAL_GAUSS_REFLECT_TWICE; RING_HOMOMORPHISM_0; BEAL_GAUSS_REFLECT;
    POLY_RING]);;

(* The real price of a flexible price depends on the values on the format *)
let BEAL_GAUSS_SIGN_REAL_CONGR = prove
 (`!(k:A ring) v (P:flex_price) L TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> rh_flex_price_real P L U = rh_flex_price_real P L TT`,
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR]);;

(* The price of a price model is a flexible price *)
let BEAL_GAUSS_SIGN_PM_FLEX = prove
 (`!p:beal_pmb.
        beal_cone_price_model p
        ==> rh_flex_price (beal_cone_pm_ring p) (beal_cone_pm_av p)
                          (beal_cone_pm_price p)`,
  ASM_SMT_TAC[BEAL_CONE_PM_PLANE_PRICE; rh_plane_price; RH_PRICE_FLEX_PRICE]);;

(* The price of the reflected tensor is the price at the signed variables *)
let BEAL_GAUSS_SIGN_POLY_REFLECT = prove
 (`!(ka:A ring) (nu:V->bool) s a (p:beal_pmb) L P w.
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN ring_carrier (poly_ring ka nu))
        ==> beal_gauss_poly ka nu a p L
              (\x. beal_gauss_reflect ka nu s (P x)) w =
            rh_flex_price_real (beal_cone_pm_price p) L
              (\x. poly_extend (ka,beal_cone_pm_ring p)
                     (beal_gauss_arena_emb a)
                     (beal_gauss_signed (beal_cone_pm_ring p) s
                        (beal_gauss_arena_x nu a w)) (P x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_poly; beal_gauss_arena_eval] THEN
  ASM_SMT_TAC[BEAL_GAUSS_SIGN_REAL_CONGR; BEAL_GAUSS_SIGN_PM_FLEX; POLY_EXTEND;
    BEAL_GAUSS_REFLECT_EVAL; beal_gauss_arena; BEAL_GAUSS_ARENA_X]);;

let BEAL_GAUSS_REFLECT_LE = prove
 (`!(ka:A ring) (nu:idx->bool) s a (p:beal_pmb) L P w.
        FINITE nu /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu)
        ==> beal_gauss_poly ka nu a p L
              (\x. beal_gauss_reflect ka nu s (P x)) w <=
            beal_gauss_poly ka nu a p L P w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_INT_POLY_CARRIER) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SIGN_POLY_REFLECT] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_GOOD_GENERIC) THEN
  MATCH_MP_TAC BEAL_GAUSS_DOMINATES_EVAL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[beal_gauss_dominates; REAL_LE_REFL];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN REWRITE_TAC[beal_gauss_signed] THEN
    ASM_SMT_TAC[RING_NEG; BEAL_GAUSS_ARENA_X];
    ASM_SMT_TAC[beal_gauss_signed; BEAL_GAUSS_ARENA_GENERIC_AV_X;
      ABSOLUTE_VALUE_NEG; BEAL_GAUSS_ARENA_X];
    MP_TAC(ISPECL
     [`ka:A ring`; `beal_cone_pm_ring (p:beal_pmb)`; `nu:idx->bool`;
      `a:beal_arena`; `w:idx->real`;
      `tr_tensor_layout_fmt (L:(real^2)layout)`;
      `\x:idx. beal_gauss_reflect (ka:A ring) (nu:idx->bool) s
                 ((P:idx->(idx->num)->A) x)`] BEAL_GAUSS_EVAL_NE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ; BEAL_GAUSS_REFLECT;
       RING_HOMOMORPHISM_IN_CARRIER; BEAL_GAUSS_REFLECT_NE];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:idx` THEN
      REWRITE_TAC[beal_gauss_arena_eval] THEN
      ASM_SMT_TAC[BEAL_GAUSS_REFLECT_EVAL; beal_gauss_arena;
        BEAL_GAUSS_ARENA_X]]]);;

let BEAL_GAUSS_REFLECT_EQ = prove
 (`!(ka:A ring) (nu:idx->bool) s a (p:beal_pmb) L P w.
        FINITE nu /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu)
        ==> beal_gauss_poly ka nu a p L
              (\x. beal_gauss_reflect ka nu s (P x)) w =
            beal_gauss_poly ka nu a p L P w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_REFLECT_LE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_INT_POLY_CARRIER) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:idx->bool`; `s:idx->bool`; `a:beal_arena`;
    `p:beal_pmb`; `L:(real^2)layout`;
    `\x:idx. beal_gauss_reflect (ka:A ring) (nu:idx->bool) s
               ((P:idx->(idx->num)->A) x)`;
    `w:idx->real`] BEAL_GAUSS_REFLECT_LE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_REFLECT_NE; BEAL_GAUSS_REFLECT_INT; beal_gauss_arena];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= c ==> y <= c`) THEN
  REWRITE_TAC[beal_gauss_poly] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC BEAL_GAUSS_SIGN_REAL_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_pm_ring (p:beal_pmb)`; `beal_cone_pm_av (p:beal_pmb)`] THEN
  ASM_SIMP_TAC[BEAL_GAUSS_SIGN_PM_FLEX; beal_gauss_arena_eval; POLY_EXTEND;
               BEAL_GAUSS_REFLECT_TWICE]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean hypothesis with sign copies, and the product formula.     *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_sign_arch = new_definition
 `beal_gauss_sign_arch (k:K ring) (ka:A ring) (nu:V->bool) (X:idx->bool)
                       (J:Q->bool) (i:K->A) (P:idx->(V->num)->A)
                       (r:(K->complex)->V->real) (M:(K->complex)->real)
                       (sn:Q->V->bool) <=>
    !sg z. ring_homomorphism (ka,complex_ring) sg /\
           (!v. v IN nu
                ==> norm (z v) =
                    exp (r (RESTRICTION (ring_carrier k) (\x. sg (i x))) v))
           ==> product J
                 (\j. beal_gauss_anorm ka X sg
                        (beal_gauss_signed complex_ring (sn j) z) P) <=
               exp (&(CARD J) *
                    M (RESTRICTION (ring_carrier k) (\x. sg (i x))))`;;

(* The tensor product of the reflections over the sign copies: integrality *)
let BEAL_GAUSS_SIGN_TPI_INT = prove
 (`!(ka:A ring) (nu:V->bool) (X:idx->bool) (J:Q->bool) sn P x.
        field ka /\ FINITE J /\
        (!x. x IN X ==> P x IN beal_gauss_int_poly ka nu) /\
        x IN ixpi J (\j. X)
        ==> tr_tensor_tpi (poly_ring ka nu) J
              (\j x. beal_gauss_reflect ka nu (sn j) (P x)) x IN
            beal_gauss_int_poly ka nu`,
  ASM_SMT_TAC[tr_tensor_tpi; IN_SUBRING_PRODUCT; BEAL_GAUSS_INT_POLY_SUBRING;
    BEAL_GAUSS_REFLECT_INT; TR_BASIC_IXAPP_IN_IXPI]);;

(* The tensor product of the reflections is not zero *)
let BEAL_GAUSS_SIGN_TPI_NE = prove
 (`!(ka:A ring) (nu:V->bool) (X:idx->bool) (J:Q->bool) sn P.
        field ka /\ FINITE J /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        (?x. x IN X /\ ~(P x = poly_0 ka))
        ==> ?x. x IN ixpi J (\j. X) /\
                ~(tr_tensor_tpi (poly_ring ka nu) J
                    (\j x. beal_gauss_reflect ka nu (sn j) (P x)) x =
                  poly_0 ka)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (ka:A ring) (nu:V->bool)`; `J:Q->bool`; `\j:Q. (X:idx->bool)`;
    `\(j:Q) (x:idx). beal_gauss_reflect (ka:A ring) (nu:V->bool) (sn j)
                       ((P:idx->(V->num)->A) x)`] RH_TPI_NE_ZERO) THEN
  REWRITE_TAC[POLY_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
    GSYM(CONJUNCT1 POLY_RING)] THEN ASM_SMT_TAC[BEAL_GAUSS_REFLECT;
    RING_HOMOMORPHISM_IN_CARRIER; BEAL_GAUSS_REFLECT_NE]);;

(* The archimedean bound of the tensor product from beal_gauss_sign_arch *)
let BEAL_GAUSS_SIGN_TPI_ARCH = prove
 (`!(k:K ring) (ka:A ring) (nu:V->bool) (X:idx->bool) (J:Q->bool) i P r M
    sn.
        FINITE X /\ FINITE J /\
        (!x. x IN X ==> P x IN ring_carrier (poly_ring ka nu)) /\
        beal_gauss_sign_arch k ka nu X J i P r M sn
        ==> beal_gauss_poly_arch k ka nu (ixpi J (\j. X)) i
              (tr_tensor_tpi (poly_ring ka nu) J
                 (\j x. beal_gauss_reflect ka nu (sn j) (P x)))
              r (\sg. &(CARD J) * M sg)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_gauss_sign_arch; beal_gauss_poly_arch] THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `nu:V->bool`; `X:idx->bool`; `J:Q->bool`; `sg:A->complex`;
    `z:V->complex`;
    `\(j:Q) (x:idx). beal_gauss_reflect (ka:A ring) (nu:V->bool) (sn j)
                       ((P:idx->(V->num)->A) x)`] BEAL_GAUSS_ANORM_TPI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_REFLECT; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sg:A->complex`; `z:V->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= c ==> x <= c`) THEN
  ASM_SMT_TAC[PRODUCT_EQ; beal_gauss_anorm; SUM_EQ; BEAL_GAUSS_REFLECT_EVAL;
    COMPLEX_RING_CLAUSES]);;

(* The price of the tensor product of the reflections is the multiple of the *)
(* price of the tensor                                                       *)
let BEAL_GAUSS_SIGN_TPI_POLY = prove
 (`!(ka:A ring) (nu:idx->bool) (J:Q->bool) sn a (p:beal_pmb) L P w.
        FINITE nu /\ FINITE J /\ beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        beal_gauss_good ka a p /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu)
        ==> beal_gauss_poly ka nu a p (tr_tensor_layout_pi J (\j. L))
              (tr_tensor_tpi (poly_ring ka nu) J
                 (\j x. beal_gauss_reflect ka nu (sn j) (P x))) w =
            &(CARD J) * beal_gauss_poly ka nu a p L P w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_INT_POLY_CARRIER) THEN
  ABBREV_TAC
   `ev = beal_gauss_arena_eval (ka:A ring) (beal_cone_pm_ring (p:beal_pmb))
           (nu:idx->bool) (a:beal_arena) w` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring ka nu,beal_cone_pm_ring (p:beal_pmb))
                      (ev:((idx->num)->A)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_ARENA_EVAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SIGN_PM_FLEX) THEN
  ASM_SIMP_TAC[beal_gauss_poly] THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_ring (p:beal_pmb)`; `beal_cone_pm_av (p:beal_pmb)`;
    `beal_cone_pm_price (p:beal_pmb)`;
    `tr_tensor_layout_pi (J:Q->bool) (\j. (L:(real^2)layout))`;
    `tr_tensor_tpi (beal_cone_pm_ring (p:beal_pmb)) (J:Q->bool)
       (\j x. (ev:((idx->num)->A)->B)
                (beal_gauss_reflect (ka:A ring) (nu:idx->bool)
                   ((sn:Q->idx->bool) j) ((P:idx->(idx->num)->A) x)))`;
    `\x. (ev:((idx->num)->A)->B)
           (tr_tensor_tpi (poly_ring (ka:A ring) (nu:idx->bool)) (J:Q->bool)
              (\j x. beal_gauss_reflect ka nu ((sn:Q->idx->bool) j)
                       ((P:idx->(idx->num)->A) x)) x)`]
   BEAL_GAUSS_SIGN_REAL_CONGR) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI] THEN ANTS_TAC THENL
   [REWRITE_TAC[tr_tensor_tpi; RING_PRODUCT] THEN
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT th) o lhand o snd)) THEN
    ASM_SMT_TAC[o_DEF; TR_BASIC_IXAPP_IN_IXPI; BEAL_GAUSS_REFLECT;
      RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
   [`beal_cone_pm_ring (p:beal_pmb)`; `beal_cone_pm_av (p:beal_pmb)`]
   (INST_TYPE [`:Q`,`:B`] RH_FLEX_PRICE_REAL_TPI)) o lhand o snd) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BEAL_GAUSS_REFLECT];
      X_GEN_TAC `j:Q` THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
      MATCH_MP_TAC BEAL_GAUSS_EVAL_NE THEN ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ;
        BEAL_GAUSS_REFLECT_NE; BEAL_GAUSS_REFLECT;
          RING_HOMOMORPHISM_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "ev" THEN
  ASM_SIMP_TAC[REWRITE_RULE[beal_gauss_poly] BEAL_GAUSS_REFLECT_EQ; SUM_CONST]);;

let BEAL_GAUSS_CORE_PF_SIGN = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) d M (nu:idx->bool) (J:Q->bool)
    L P sn.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\ FINITE nu /\ FINITE J /\ ~(J = {}) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(P x = poly_0 ka)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> P x IN beal_gauss_int_poly ka nu) /\
        beal_gauss_sign_arch k ka nu (tr_tensor_layout_fmt L) J i P
          (beal_gauss_params_radius d) M sn
        ==> beal_gauss_polynomial_formula k S d M
              (beal_gauss_system_poly_prof ka nu S L P)
              (beal_gauss_system_poly_prof ka nu S L P
                 (beal_gauss_system_cold S) (beal_gauss_params_w d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (ka:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_SYSTEM_BASE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_INT_POLY_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_COLD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_CORE_COLD_GOOD) THEN
  ABBREV_TAC
   `Qt = tr_tensor_tpi (poly_ring (ka:A ring) (nu:idx->bool)) (J:Q->bool)
           (\j x. beal_gauss_reflect ka nu ((sn:Q->idx->bool) j)
                    ((P:idx->(idx->num)->A) x))` THEN
  ABBREV_TAC `L' = tr_tensor_layout_pi (J:Q->bool) (\j. (L:(real^2)layout))` THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (L':(real^2)layout) =
    ixpi (J:Q->bool) (\j. tr_tensor_layout_fmt (L:(real^2)layout))`
  ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (L':(real^2)layout)
        ==> (Qt:idx->(idx->num)->A) x IN beal_gauss_int_poly ka nu`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Qt" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_GAUSS_SIGN_TPI_INT THEN
    EXISTS_TAC `tr_tensor_layout_fmt (L:(real^2)layout)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(p:beal_pmb) w.
        beal_cone_price_model p /\
        beal_cone_pm_ring p = beal_gauss_system_ring (S:beal_gsys) /\
        beal_gauss_good (ka:A ring) (beal_gauss_system_arena S) p
        ==> beal_gauss_system_poly_prof ka (nu:idx->bool) S L' Qt p w =
            &(CARD (J:Q->bool)) *
            beal_gauss_system_poly_prof ka nu S L P p w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_system_poly_prof] THEN
    MAP_EVERY EXPAND_TAC ["L'"; "Qt"] THEN
    MATCH_MP_TAC BEAL_GAUSS_SIGN_TPI_POLY THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`ka:A ring`; `i:K->A`;
    `beal_gauss_system_poly_prof (ka:A ring) (nu:idx->bool) (S:beal_gsys)
       L' (Qt:idx->(idx->num)->A)`;
    `beal_gauss_system_poly_prof (ka:A ring) (nu:idx->bool) (S:beal_gsys)
       L' (Qt:idx->(idx->num)->A) (beal_gauss_system_cold S)
       (beal_gauss_params_w
         (d:((K->bool)->bool)#real#(idx->real)#((K->complex)->idx->real)#
            ((K->complex)->idx->real)#real))`;
    `&(CARD (J:Q->bool))`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0];
    MATCH_MP_TAC BEAL_GAUSS_CORE_PF_POLY THEN
    EXISTS_TAC `i:K->A` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Qt" THEN ASM_SIMP_TAC[BEAL_GAUSS_SIGN_TPI_NE];
      ASM_SMT_TAC[BEAL_GAUSS_SIGN_TPI_ARCH; TR_TENSOR_LAYOUT_FINITE]];
    ASM_SMT_TAC[BEAL_GAUSS_CORE_BOUNDED_POLY; BEAL_GAUSS_MEM_INT_POLY];
    ASM_SIMP_TAC[BEAL_GAUSS_CORE_BOUNDED_POLY];
    ASM_SMT_TAC[beal_gauss_system_ring]]);;

type_invention_error := false;;
