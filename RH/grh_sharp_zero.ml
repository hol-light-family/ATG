(* ========================================================================= *)
(* The trivial zeros of the continuation of the Dedekind zeta function,      *)
(* exactly. For a number field k and an entire g with                        *)
(* g s = (s - 1) dedekind_zeta k s for Re s > 1: g vanishes at 0 iff k has   *)
(* at least two infinite places, and at a negative integer -n iff n is even  *)
(* or k has a complex place.                                                 *)
(*                                                                           *)
(*   ERH_GRH_DEDEKIND_ZETA_ZERO_AT_0                                         *)
(*   |- !k g. number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) dedekind_zeta k s)       *)
(*            ==> (g(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))      *)
(*                                                                           *)
(*   ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS                                     *)
(*   |- !k g. number_field k /\ g holomorphic_on (:complex) /\               *)
(*            (!s. &1 < Re s ==> g s = (s - Cx(&1)) dedekind_zeta k s)       *)
(*            ==> (!n. 1 <= n                                                *)
(*                     ==> (g(--Cx(&n)) = Cx(&0) <=>                         *)
(*                          EVEN n \/ ~(complex_infinite_places k = {}))) /\ *)
(*                (g(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))      *)
(*                                                                           *)
(* (k:A ring; products are written as juxtaposition in the comments.) The    *)
(* first conjunct is ERH_GRH_DEDEKIND_ZETA_NEG_ZEROS (RH/erh_grh_sharp.ml).  *)
(* By ERH_GRH_DEDEKIND_ZETA_ZEROS (RH/grh_strong_erh.ml) every zero of       *)
(* g has real part 1/2 or is a nonpositive integer; the theorem here says    *)
(* which nonpositive integers are zeros.                                     *)
(* With r1 real and r2 complex places, the Dedekind zeta function of k has   *)
(* order r1 + r2 - 1 at 0 and g(0) is minus its value at 0, so g(0) = 0 iff  *)
(* k has at least 2 infinite places.                                         *)
(*                                                                           *)
(* Route.                                                                    *)
(*  - g = h for the continuation h = Q Zt of the trivial character           *)
(*    (ERH_GRH_SHARP_TRIVIAL_DATA, with ERH_GRH_SHARP_CONTINUATION of        *)
(*    RH/erh_grh_sharp.ml and ERH_GRH_SHARP_EQ_EULER of                      *)
(*    RH/erh_tate_polar.ml), so                                              *)
(*    g(0) = Q(0) Zt(0), and Zt(0) <> 0 by the functional equation           *)
(*    cv Zt(1) = cw(0) Zt(0), as cv Zt(1) <> 0 (h(1) <> 0);                  *)
(*  - with r = CARD(infinite_places k) = r1 + r2                             *)
(*    (ERH_GRH_SHARP_CARD_PLACES) and the recurrence                         *)
(*    1/Gamma(z) = z / Gamma(z + 1) (ERH_GRH_SHARP_RECIP_CGAMMA), the Gamma  *)
(*    factor G = erh_tate_arch_gamma k {} has 1/G(s) = s^r U(s) with U       *)
(*    entire and U(0) <> 0 (ERH_GRH_SHARP_GAMMA_INV_FACTOR), so              *)
(*    Q(s) = s^(r - 1) U(s) / c0 for s <> 0;                                 *)
(*  - Q is continuous at 0, so Q(0) = 0^(r - 1) U(0) / c0, which is 0 iff    *)
(*    r >= 2 (r >= 1 always): ERH_GRH_SHARP_Q_AT_0. No derivative of         *)
(*    1/Gamma is needed.                                                     *)
(* Of the theorem of RH/extended_riemann_hypothesis.ml the proofs use,       *)
(* through ERH_GRH_SHARP_CONTINUATION, that g(1) <> 0; its statement on the  *)
(* critical line is not used here.                                           *)
(*                                                                           *)
(* The theorem ERH_GRH_TATE_TRIVIAL_DATA (RH/erh_grh_tate.ml) does not say   *)
(* that Q is holomorphic, and without that the value Q(0) is not determined  *)
(* (only the product Q(0) Zt(0) is). The forms with two more conjuncts,      *)
(* Q holomorphic_on (:complex) and Zt holomorphic_on (:complex), are         *)
(* ERH_TATE_POLAR_ALGEBRA_ENTIRE and ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE of   *)
(* RH/erh_tate_polar.ml; ERH_GRH_SHARP_ALGEBRA and                           *)
(* ERH_GRH_SHARP_TRIVIAL_DATA are these two theorems.                        *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ERH_GRH_SHARP_TRIVIAL_DATA   ERH_GRH_TATE_TRIVIAL_DATA plus Q and Zt    *)
(*       holomorphic_on (:complex);                                          *)
(*   ERH_GRH_SHARP_CARD_PLACES   CARD(infinite_places k) =                   *)
(*       CARD(real_embeddings k) + CARD(complex_infinite_places k);          *)
(*   ERH_GRH_SHARP_RECIP_CGAMMA   inv(cgamma z) = z inv(cgamma(z + 1));      *)
(*   ERH_GRH_SHARP_GAMMA_INV_FACTOR   inv(erh_tate_arch_gamma k {} s) =      *)
(*       s pow CARD(infinite_places k) U(s), U entire, U(0) <> 0;            *)
(*   ERH_GRH_SHARP_Q_AT_0   for Q continuous at 0 with                       *)
(*       Q s = inv(c0 G s) / s off 0, c0 > 0: Q(0) = 0 iff                   *)
(*       2 <= CARD(infinite_places k).                                       *)
(*                                                                           *)
(* Encoding. number_field k, dedekind_zeta k and the Gamma factor are as in  *)
(* RH/grh_strong_erh.ml. infinite_places k (ANT/infinite_places.ml) is       *)
(* the set of the functions \x. norm(e x) for the complex embeddings e of    *)
(* k, real_embeddings k (same file) the set of the embeddings with real      *)
(* values, and complex_infinite_places k (FLT/infinite_adele_mixed.ml)       *)
(* the set of the infinite places that do not come from a real embedding.    *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_tate_polar.ml";;
needs "RH/erh_grh_tate.ml";;
needs "RH/grh_strong_erh.ml";;
needs "RH/erh_grh_sharp.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The algebra of the continuation, with the formula for Q and with Q and Zt *)
(* entire. It is ERH_TATE_POLAR_ALGEBRA_ENTIRE.                              *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_ALGEBRA = prove
 (`!(Ef:complex->complex) (Eg:complex->complex) (Zf:complex->complex)
    (Zg:complex->complex) (G:complex->complex) V cv c1 c2 f00 g00 c0 cd N
    (fam:complex->B->complex) (X:B->bool).
     Ef holomorphic_on (:complex) /\ Eg holomorphic_on (:complex) /\
     &0 < V /\ ~(cv = Cx(&0)) /\ &0 < c1 /\ Cx c1 * Cx c2 = cv pow 2 /\
     ~(g00 = Cx(&0)) /\ &0 < c0 /\
     (!s. cv * Ef(Cx(&1) - s) = Cx c1 * Eg s) /\
     (!s. &1 < Re s
          ==> Zf s = Ef s + Cx V * (Cx c1 * inv cv * g00 / (s - Cx(&1)) -
                                    f00 / s) /\
              Zg s = Eg s + Cx V * (Cx c2 * inv cv * f00 / (s - Cx(&1)) -
                                    g00 / s) /\
              Zg s = cd * Cx N cpow s * Zf s /\
              ?w. (fam s family_products w) X /\ Zf s = Cx c0 * G s * w) /\
     (\s. inv(G s)) holomorphic_on (:complex) /\ G(Cx(&0)) = Cx(&0) /\
     (!s. &0 < Re s ==> ~(G s = Cx(&0)))
     ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
          (cw:complex->complex).
           h holomorphic_on (:complex) /\
           Q holomorphic_on (:complex) /\
           Zt holomorphic_on (:complex) /\
           (!s. h s = Q s * Zt s) /\
           ~(h(Cx(&1)) = Cx(&0)) /\
           (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
           (!s. ~(s = Cx(&0)) ==> Q s = inv(Cx c0 * G s) / s) /\
           (!s. &1 < Re s
                ==> (fam s family_products (h s / (s - Cx(&1)))) X) /\
           (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  MATCH_ACCEPT_TAC ERH_TATE_POLAR_ALGEBRA_ENTIRE);;

(* ------------------------------------------------------------------------- *)
(* The continuation data of the trivial character with Q and Zt entire:      *)
(* ERH_GRH_TATE_TRIVIAL_DATA with two more conjuncts. It is                  *)
(* ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE.                                       *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_TRIVIAL_DATA = prove
 (`!k:A ring.
        number_field k
        ==> ?(h:complex->complex) (Q:complex->complex) (Zt:complex->complex)
             (cv:complex) (cw:complex->complex) (c0:real).
              h holomorphic_on (:complex) /\
              Q holomorphic_on (:complex) /\
              Zt holomorphic_on (:complex) /\
              (!s. h s = Q s * Zt s) /\
              ~(h(Cx(&1)) = Cx(&0)) /\
              (!s. &0 < Re s ==> ~(Q s = Cx(&0))) /\
              &0 < c0 /\
              (!s. ~(s = Cx(&0))
                   ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s) /\
              (!s. &1 < Re s
                   ==> ((\P. inv(erh_hecke_euler_den k (\x. Cx(&1)) P s))
                        family_products (h s / (s - Cx(&1))))
                       (tr_arith_fin_place k)) /\
              ~(cv = Cx(&0)) /\
              (!s. cv * Zt(Cx(&1) - s) = cw s * Zt s)`,
  MATCH_ACCEPT_TAC ERH_TATE_POLAR_TRIVIAL_DATA_ENTIRE);;

(* ------------------------------------------------------------------------- *)
(* The number of infinite places is r1 + r2.                                 *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_CARD_PLACES = prove
 (`!k:A ring.
        number_field k
        ==> CARD(infinite_places k) =
            CARD(real_embeddings k) + CARD(complex_infinite_places k)`,
  ASM_SMT_TAC[ERH_TATE_ARCH_REAL_EMBEDDINGS; real_infinite_places;
    CARD_IMAGE_INJ; ERH_TATE_ARCH_REAL_PLACES_BIJ; CARD_UNION_EQ;
    FINITE_INFINITE_PLACES; REAL_COMPLEX_INFINITE_PLACES_SUBSET;
    complex_infinite_places]);;

(* ------------------------------------------------------------------------- *)
(* The reciprocal Gamma function: 1/Gamma(z) = z / Gamma(z + 1) for all z    *)
(* (also at the poles, where cgamma is 0 in HOL), the two local factors      *)
(* of the Gamma factor and the regrouping of powers.                         *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_RECIP_CGAMMA = prove
 (`!z. inv(cgamma z) = z * inv(cgamma(z + Cx(&1)))`,
  ASM_SMT_TAC[CGAMMA_RECURRENCE_ALT; COMPLEX_INV_DIV; complex_div]);;

let ERH_GRH_SHARP_GAMMA_R_INV = prove
 (`!s. inv(Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2))) =
       s * (Cx pi cpow (s / Cx(&2)) *
            inv(cgamma(s / Cx(&2) + Cx(&1))) / Cx(&2))`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_INV_MUL; CPOW_NEG; COMPLEX_INV_INV] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ERH_GRH_SHARP_RECIP_CGAMMA] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let ERH_GRH_SHARP_GAMMA_C_INV = prove
 (`!s. inv(Cx(&2 * pi) cpow (--s) * cgamma s) =
       s * (Cx(&2 * pi) cpow s * inv(cgamma(s + Cx(&1))))`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_INV_MUL; CPOW_NEG; COMPLEX_INV_INV] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ERH_GRH_SHARP_RECIP_CGAMMA] THEN
  CONV_TAC COMPLEX_RING);;

let ERH_GRH_SHARP_RECIP_CGAMMA_HOLOMORPHIC = prove
 (`!f. f holomorphic_on (:complex)
       ==> (\s. inv(cgamma(f s))) holomorphic_on (:complex)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\s. inv(cgamma((f:complex->complex) s))) = (inv o cgamma) o f`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_COMPOSE; HOLOMORPHIC_ON_RECIP_CGAMMA]);;

let ERH_GRH_SHARP_POW_LEMMA = prove
 (`!(s:complex) x y m n.
        (s * x) pow m * (s * y) pow n = s pow (m + n) * (x pow m * y pow n)`,
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The reciprocal of the Gamma factor of the trivial character has a zero    *)
(* of order exactly r1 + r2 at 0: inv(G s) = s pow (r1 + r2) U(s) with U     *)
(* entire and U(0) <> 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_GAMMA_INV_FACTOR = prove
 (`!k:A ring.
        number_field k
        ==> ?U. U holomorphic_on (:complex) /\ ~(U(Cx(&0)) = Cx(&0)) /\
                !s. inv(erh_tate_arch_gamma k {} s) =
                    s pow CARD(infinite_places k) * U s`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_TATE_ARCH_REAL_EMBEDDINGS) THEN
  ASM_SIMP_TAC[ERH_GRH_SHARP_CARD_PLACES] THEN
  EXISTS_TAC
   `\s. (Cx pi cpow (s / Cx(&2)) *
         inv(cgamma(s / Cx(&2) + Cx(&1))) / Cx(&2)) pow
        CARD(real_embeddings (k:A ring)) *
        (Cx(&2 * pi) cpow s * inv(cgamma(s + Cx(&1)))) pow
        CARD(complex_infinite_places k)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[complex_div] THEN
    REPEAT(FIRST
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_POW;
      MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT;
      MATCH_MP_TAC ERH_GRH_SHARP_RECIP_CGAMMA_HOLOMORPHIC]) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; CGAMMA_1;
      COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
      CPOW_EQ_0; CX_INJ; COMPLEX_INV_EQ_0; PI_NZ; REAL_ENTIRE; REAL_OF_NUM_EQ;
      ARITH_EQ];
    X_GEN_TAC `s:complex` THEN
    ASM_SIMP_TAC[erh_tate_arch_gamma; erh_tate_arch_gamma_r; NOT_IN_EMPTY;
      COMPLEX_ADD_RID; CPRODUCT_CONST] THEN
    ASM_SMT_TAC[COMPLEX_INV_MUL; COMPLEX_POW_INV; ERH_GRH_SHARP_GAMMA_R_INV;
      ERH_GRH_SHARP_GAMMA_C_INV; ERH_GRH_SHARP_POW_LEMMA]]);;

(* ------------------------------------------------------------------------- *)
(* Hence Q(s) = inv(c0 G s) / s, continuous at 0, vanishes at 0 iff          *)
(* r1 + r2 >= 2 (Q = s pow (r1 + r2 - 1) U(s) / c0 off 0, and limits).       *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_SHARP_Q_AT_0 = prove
 (`!(k:A ring) (Q:complex->complex) c0.
        number_field k /\ &0 < c0 /\ Q continuous (at (Cx(&0))) /\
        (!s. ~(s = Cx(&0))
             ==> Q s = inv(Cx c0 * erh_tate_arch_gamma k {} s) / s)
        ==> (Q(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `U:complex->complex` STRIP_ASSUME_TAC o
    MATCH_MP ERH_GRH_SHARP_GAMMA_INV_FACTOR) THEN
  SUBGOAL_THEN `?m. CARD(infinite_places (k:A ring)) = m + 1`
  (X_CHOOSE_THEN `m:num` (fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])) THENL
   [EXISTS_TAC `CARD(infinite_places (k:A ring)) - 1` THEN
    ASM_SMT_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES; INFINITE_PLACES_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:complex->complex)(Cx(&0)) =
    inv(Cx c0) * Cx(&0) pow m * (U:complex->complex)(Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `at (Cx(&0))` LIM_UNIQUE) THEN
    EXISTS_TAC `Q:complex->complex` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM CONTINUOUS_AT]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\s:complex. inv(Cx c0) * s pow m * (U:complex->complex) s`; `&1`] THEN
    REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_INV_MUL; COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
      SUBGOAL_THEN `~(Cx c0 = Cx(&0))` MP_TAC THENL
       [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
      UNDISCH_TAC `~(w = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\s:complex. inv(Cx c0) * s pow m * (U:complex->complex) s)
      holomorphic_on (:complex)`
    MP_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
        HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID];
      ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
        CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; CONTINUOUS_AT]];
    ASM_SMT_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ; COMPLEX_POW_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The sharp form at 0: g(0) = Q(0) Zt(0) with Zt(0) <> 0.                   *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DEDEKIND_ZETA_ZERO_AT_0 = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> (g(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))`,
  ASM_SMT_TAC[ERH_GRH_SHARP_CONTINUATION; ERH_GRH_SHARP_TRIVIAL_DATA;
    ERH_GRH_SHARP_EQ_EULER; COMPLEX_SUB_RZERO; COMPLEX_ENTIRE;
    ERH_GRH_SHARP_Q_AT_0; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
    CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The trivial zeros of the Dedekind zeta continuation, exactly.             *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DEDEKIND_ZETA_TRIVIAL_ZEROS = prove
 (`!(k:A ring) g.
        number_field k /\ g holomorphic_on (:complex) /\
        (!s. &1 < Re s ==> g s = (s - Cx(&1)) * dedekind_zeta k s)
        ==> (!n. 1 <= n
                 ==> (g(--Cx(&n)) = Cx(&0) <=>
                      EVEN n \/ ~(complex_infinite_places k = {}))) /\
            (g(Cx(&0)) = Cx(&0) <=> 2 <= CARD(infinite_places k))`,
  ASM_SMT_TAC[ERH_GRH_DEDEKIND_ZETA_NEG_ZEROS;
    ERH_GRH_DEDEKIND_ZETA_ZERO_AT_0]);;
