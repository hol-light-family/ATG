(* ========================================================================= *)
(* The generalized Riemann hypothesis for the Hecke L-functions of the       *)
(* finite-order Hecke characters of Q: for k = rational_field and a          *)
(* finite-order Hecke character om of k, every zero of the Hecke L-function  *)
(* erh_hecke_l k om {} in the strip 0 < Re s < 1 lies on the line            *)
(* Re s = 1/2.                                                               *)
(*                                                                           *)
(*   ERH_GRH_HECKE_RAT                                                       *)
(*   |- !om s. finite_order_hecke_character rational_field om /\             *)
(*             &0 < Re s /\ Re s < &1 /\                                     *)
(*             erh_hecke_l rational_field om {} s = Cx(&0)                   *)
(*             ==> Re s = &1 / &2                                            *)
(*                                                                           *)
(* It is reached from the extended Riemann hypothesis of                     *)
(* RH/extended_riemann_hypothesis.ml through GRH for Dirichlet L-functions   *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE of RH/grh_main.ml).                    *)
(*                                                                           *)
(* Encodings.                                                                *)
(*  - Q is rational_field (Library/fieldtheory.ml: the rational numbers      *)
(*    inside the reals, a subfield of real_ring, so A = real), the field of  *)
(*    the Hecke characters of FLT/dirichletidele.ml; it is a number          *)
(*    field by NUMBER_FIELD_RATIONAL_FIELD, so the statement has no          *)
(*    number_field hypothesis. om is a function on the idele type over real  *)
(*    with finite_order_hecke_character rational_field om                    *)
(*    (FLT/heckechar.ml; see RH/erh_hecke_defs.ml for the encoding).         *)
(*  - erh_hecke_l k om {} (RH/erh_hecke_l.ml, with S = {}: no place          *)
(*    omitted) is the specified continuation of the full Hecke L-function    *)
(*    (ERH_HECKE_L_IS_L of RH/erh_hecke_theory.ml): for Re s > 1 it is the   *)
(*    Euler product over all finite places P of                              *)
(*    inv(1 - erh_hecke_euler k om P N(P)^-s), the Euler value being         *)
(*    om(uniformizer_idele k P) at an unramified P and 0 at a ramified P     *)
(*    (so the factor is 1 there); it is analytic at every s other than 1     *)
(*    and in normal form at 1, where the trivial character has its pole      *)
(*    (and the value 0 there). The theorem speaks only of the strip, so the  *)
(*    point 1 plays no role.                                                 *)
(*  - The places of Q are the ideals (p) = ideal_generated                   *)
(*    (ring_of_integers rational_field) {&p}, p prime, with norm p           *)
(*    (ERH_GRH_HECKE_RAT_PRIME_PLACE, _PLACE_CASES, _PLACE_INJ).             *)
(*                                                                           *)
(* How om is matched with a Dirichlet character: by                          *)
(* FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR (FLT/dirichletidele.ml)           *)
(* there are N, not 0, and a Dirichlet character c mod N with                *)
(* om = dirichlet_idele_char N c on the ideles. At a prime p not dividing N  *)
(* at which om is unramified the Euler value of om at (p) is c p             *)
(* (ERH_GRH_HECKE_RAT_EULER: the value of dirichlet_idele_char N c at the    *)
(* uniformizer idele of (p) is c p, ERH_GRH_HECKE_RAT_CHI_UNIF).             *)
(* The character c need not be primitive; the finitely many other primes     *)
(* (those dividing N and those where om is ramified) form a finite set X.    *)
(*                                                                           *)
(* Route. Write L(s,om) for erh_hecke_l rational_field om {} s, L(s,c) for   *)
(* dirichlet_lfunction N c s and om(p) for the Euler value of om at (p).     *)
(* For Re s > 1, comparing the Euler products prime by prime,                *)
(*   L(s,om) times the product over X of (1 - om(p) p^-s)                    *)
(*   = L(s,c) times the product over X of (1 - c(p) p^-s)                    *)
(* (ERH_GRH_HECKE_RAT_COMPARE); both sides are analytic on C minus {1}, so   *)
(* they agree there by the identity theorem                                  *)
(* (ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY). In the strip the factors          *)
(* 1 - c(p) p^-s do not vanish, so a zero of L(s,om) is a zero of            *)
(* dirichlet_lfunction N c, which is on the line by                          *)
(* ERH_GRH_DIRICHLET_L_CRITICAL_LINE.                                        *)
(*                                                                           *)
(* Lemmas: ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY (the identity above on       *)
(* C minus {1}, with the matching of the Euler values outside X),            *)
(* ERH_GRH_HECKE_RAT_EULER, ERH_GRH_HECKE_RAT_CHI_UNIF and                   *)
(* ERH_GRH_HECKE_RAT_HDET (the lemmas                                        *)
(* DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_CHIU and          *)
(* _LEMMA_HDET of FLT/dirichletidele.ml), ERH_GRH_HECKE_RAT_EULER_PRIMES     *)
(* (the Euler product of erh_hecke_l over the rational primes p up to n),    *)
(* and the generic ERH_GRH_HECKE_RAT_CPRODUCT_EXCISE and _CPRODUCT_COMPARE.  *)
(* FLT/dirichletidele.ml is in the closure of RH/grh_main.ml, the one file   *)
(* that this file needs.                                                     *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/grh_main.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The finite places of Q.                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_HECKE_RAT_PRIME_PLACE = prove
 (`!p. prime p
       ==> ideal_generated (ring_of_integers rational_field) {&p}
             IN tr_arith_fin_place rational_field /\
           ideal_norm (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) = p`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; RAT_IDELE_PRIME_IDEALS];
    ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated rational_field {} = rational_field`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED; rational_field];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num rational_field p = &p:real` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [rational_field]
    THEN REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; REAL_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `&p:int`]
    RING_OF_INTEGERS_IDEAL_NORM_INTEGER) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD; INT_OF_NUM_EQ;
               PRIME_IMP_NZ; RING_OF_INT_OF_NUM; EXTENSION_DEGREE_REFL;
               FIELD_RATIONAL_FIELD; INT_ABS_NUM; NUM_OF_INT_OF_NUM; EXP_1]);;

let ERH_GRH_HECKE_RAT_PLACE_CASES = prove
 (`!P. P IN tr_arith_fin_place rational_field <=>
       ?p. prime p /\ P = ideal_generated (ring_of_integers rational_field) {&p}`,
  GEN_TAC THEN REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RAT_IDELE_PRIME_IDEALS]);;

let ERH_GRH_HECKE_RAT_PLACE_INJ = prove
 (`!p q. prime p /\ prime q /\
         ideal_generated (ring_of_integers rational_field) {&p} =
         ideal_generated (ring_of_integers rational_field) {&q}
         ==> p = q`,
  ASM_SMT_TAC[ERH_GRH_HECKE_RAT_PRIME_PLACE]);;

(* ------------------------------------------------------------------------- *)
(* Euler values of om at the primes not dividing N.                          *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_HECKE_RAT_HDET = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
         uniformizer_idele k P`,
  MATCH_ACCEPT_TAC
    DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_HDET);;

let ERH_GRH_HECKE_RAT_CHI_UNIF = prove
 (`!N (c:num->complex) p.
       ~(N = 0) /\ dirichlet_character N c /\ prime p /\ ~(p divides N)
       ==> dirichlet_idele_char N c
             (uniformizer_idele rational_field
               (ideal_generated (ring_of_integers rational_field) {&p})) =
           c p`,
  MATCH_ACCEPT_TAC
    DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR_LEMMA_CHIU);;

let ERH_GRH_HECKE_RAT_EULER = prove
 (`!om N (c:num->complex) p.
       ~(N = 0) /\ dirichlet_character N c /\
       (!x. x IN group_carrier(unit_group(adele_ring rational_field))
            ==> dirichlet_idele_char N c x = om x) /\
       prime p /\ ~(p divides N) /\
       hecke_unramified_at rational_field om
         (ideal_generated (ring_of_integers rational_field) {&p})
       ==> erh_hecke_euler rational_field om
             (ideal_generated (ring_of_integers rational_field) {&p}) = c p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[erh_hecke_euler] THEN
  TRANS_TAC EQ_TRANS
   `dirichlet_idele_char N c
      (uniformizer_idele rational_field
        (ideal_generated (ring_of_integers rational_field) {&p}))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`rational_field`;
      `ideal_generated (ring_of_integers rational_field) {&p:real}`]
      HCA_UNIFORMIZER_IDELE_VALUATION) THEN
    MP_TAC(SPEC `p:num` ERH_GRH_HECKE_RAT_PRIME_PLACE) THEN
    ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM;
                 NUMBER_FIELD_RATIONAL_FIELD];
    MATCH_MP_TAC ERH_GRH_HECKE_RAT_CHI_UNIF THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products and the exceptional set of primes.                               *)
(* ------------------------------------------------------------------------- *)

let erh_grh_hecke_rat_om =
  `om:((real->complex)->complex)#
      ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;;

let ERH_GRH_HECKE_RAT_CPRODUCT_EXCISE = prove
 (`!(c:A->complex) s t.
     FINITE s /\ t SUBSET s /\ (!x. x IN t ==> ~(c x = Cx(&0)))
     ==> cproduct s (\x. inv(c x)) * cproduct t c =
         cproduct s (\x. if x IN t then Cx(&1) else inv(c x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cproduct t (c:A->complex) =
    cproduct s (\x. if x IN t then c x else Cx(&1))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_SUPERSET; CPRODUCT_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[CPRODUCT_MUL; CPRODUCT_EQ; COMPLEX_MUL_RID; COMPLEX_MUL_LINV]);;

let ERH_GRH_HECKE_RAT_CPRODUCT_COMPARE = prove
 (`!(a:A->complex) b s t.
     FINITE s /\ t SUBSET s /\
     (!x. x IN s /\ ~(x IN t) ==> a x = b x) /\
     (!x. x IN t ==> ~(a x = Cx(&0)) /\ ~(b x = Cx(&0)))
     ==> cproduct s (\x. inv(a x)) * cproduct t a =
         cproduct s (\x. inv(b x)) * cproduct t b`,
  ASM_SMT_TAC[ERH_GRH_HECKE_RAT_CPRODUCT_EXCISE; CPRODUCT_EQ]);;

let ERH_GRH_HECKE_RAT_EXCEPTIONAL_FINITE = prove
 (`!om N. finite_order_hecke_character rational_field om /\ ~(N = 0)
     ==> FINITE {p | prime p /\
                    (p divides N \/
                     ~hecke_unramified_at rational_field om
                       (ideal_generated (ring_of_integers rational_field)
                          {&p}))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{p | p divides N} UNION
    {p | p IN {p | prime p} /\
         (\p. ideal_generated (ring_of_integers rational_field) {&p:real}) p
         IN {P | P IN tr_arith_fin_place rational_field /\
                 ~hecke_unramified_at rational_field om P}}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
    ASM_SMT_TAC[ERH_GRH_HECKE_RAT_PLACE_INJ; ERH_HECKE_FINITELY_RAMIFIED;
      finite_order_hecke_character; NUMBER_FIELD_RATIONAL_FIELD];
    ASM_SIMP_TAC[SUBSET; IN_UNION; IN_ELIM_THM; ERH_GRH_HECKE_RAT_PRIME_PLACE]]);;

(* ------------------------------------------------------------------------- *)
(* Euler products over the rational primes; the comparison.                  *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_HECKE_RAT_EULER_PRIMES = prove
 (`!om s. finite_order_hecke_character rational_field om /\ &1 < Re s
     ==> ((\n. cproduct {p | prime p /\ p <= n}
                 (\p. inv(erh_hecke_euler_den rational_field om
                        (ideal_generated (ring_of_integers rational_field)
                           {&p}) s)))
          --> erh_hecke_l rational_field om {} s) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\n. cproduct
            (IMAGE (\p. ideal_generated (ring_of_integers rational_field)
                          {&p:real}) {p | prime p /\ p <= n})
            (\P. inv(erh_hecke_euler_den rational_field om P s)))
     --> erh_hecke_l rational_field om {} s) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC FAMILY_PRODUCTS_SEQUENTIALLY THEN
    EXISTS_TAC `tr_arith_fin_place rational_field` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ERH_HECKE_L_EMPTY_EULER_PRODUCT; NUMBER_FIELD_RATIONAL_FIELD];
      GEN_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[ERH_GRH_FINITE_PRIMES_LE];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        MESON_TAC[ERH_GRH_HECKE_RAT_PRIME_PLACE];
        ASM_SMT_TAC[IMAGE_SUBSET]];
      REWRITE_TAC[ERH_GRH_HECKE_RAT_PLACE_CASES; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[CPRODUCT_IMAGE; ERH_GRH_HECKE_RAT_PLACE_INJ; o_DEF]);;

let ERH_GRH_HECKE_RAT_DIR_FACTOR_NONZERO = prove
 (`!N (c:num->complex) p s.
     dirichlet_character N c /\ prime p /\ &0 < Re s
     ==> ~(Cx(&1) - c p * inv(Cx(&p) cpow s) = Cx(&0))`,
  ASM_SMT_TAC[ERH_GRH_EULER_TERM_NORM; COMPLEX_SUB_0; COMPLEX_NORM_CX]);;

let ERH_GRH_HECKE_RAT_COMPARE = prove
 (`!om N (c:num->complex) X s.
     finite_order_hecke_character rational_field om /\
     ~(N = 0) /\ dirichlet_character N c /\
     FINITE X /\ (!p. p IN X ==> prime p) /\
     (!p. prime p /\ ~(p IN X)
          ==> erh_hecke_euler rational_field om
                (ideal_generated (ring_of_integers rational_field) {&p}) =
              c p) /\
     &1 < Re s
     ==> erh_hecke_l rational_field om {} s *
         cproduct X (\p. erh_hecke_euler_den rational_field om
                          (ideal_generated (ring_of_integers rational_field)
                             {&p}) s) =
         dirichlet_lfunction N c s *
         cproduct X (\p. Cx(&1) - c p * inv(Cx(&p) cpow s))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. cproduct {p | prime p /\ p <= n}
          (\p. inv(erh_hecke_euler_den rational_field om
                 (ideal_generated (ring_of_integers rational_field) {&p})
                 s)) *
        cproduct X (\p. erh_hecke_euler_den rational_field om
                          (ideal_generated (ring_of_integers rational_field)
                             {&p}) s)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[LIM_COMPLEX_RMUL; ERH_GRH_HECKE_RAT_EULER_PRIMES];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. cproduct {p | prime p /\ p <= n}
          (\p. inv(Cx(&1) - c p * inv(Cx(&p) cpow s))) *
        cproduct X (\p. Cx(&1) - (c:num->complex) p * inv(Cx(&p) cpow s))`
  THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[LIM_COMPLEX_RMUL; ERH_GRH_DIRICHLET_EULER]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `m:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ERH_GRH_HECKE_RAT_CPRODUCT_COMPARE THEN
  ASM_SMT_TAC[ERH_GRH_FINITE_PRIMES_LE; erh_hecke_euler_den;
    ERH_GRH_HECKE_RAT_PRIME_PLACE; ERH_HECKE_L_DEN_NONZERO;
    NUMBER_FIELD_RATIONAL_FIELD; ERH_GRH_HECKE_RAT_DIR_FACTOR_NONZERO]);;

let ERH_GRH_HECKE_RAT_DIR_FACTOR_HOLOMORPHIC = prove
 (`!(c:num->complex) p.
     prime p
     ==> (\s. Cx(&1) - c p * inv(Cx(&p) cpow s)) holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST;
    HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_INV; HOLOMORPHIC_ON_CPOW_RIGHT;
    HOLOMORPHIC_ON_ID; CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The identity on C minus {1} and the main theorem.                         *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY = prove
 (`!(om:real_adele->complex).
     finite_order_hecke_character rational_field om
     ==> ?N (c:num->complex) X.
           ~(N = 0) /\ dirichlet_character N c /\
           FINITE X /\ (!p. p IN X ==> prime p) /\
           (!p. prime p /\ ~(p IN X)
                ==> erh_hecke_euler rational_field om
                      (ideal_generated (ring_of_integers rational_field)
                         {&p}) = c p) /\
           (!s. ~(s = Cx(&1))
                ==> erh_hecke_l rational_field om {} s *
                    cproduct X (\p. erh_hecke_euler_den rational_field om
                                     (ideal_generated
                                        (ring_of_integers rational_field)
                                        {&p}) s) =
                    dirichlet_lfunction N c s *
                    cproduct X (\p. Cx(&1) - c p * inv(Cx(&p) cpow s)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `X = {p | prime p /\
             (p divides N \/
              ~hecke_unramified_at rational_field om
                (ideal_generated (ring_of_integers rational_field) {&p}))}` THEN
  SUBGOAL_THEN `FINITE(X:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_GRH_HECKE_RAT_EXCEPTIONAL_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN X ==> prime p` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN X)
        ==> erh_hecke_euler rational_field om
              (ideal_generated (ring_of_integers rational_field) {&p}) =
            (c:num->complex) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN EXPAND_TAC "X" THEN
    ASM_SMT_TAC[ERH_GRH_HECKE_RAT_EULER];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `c:num->complex`; `X:num->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN (:complex) DIFF {Cx(&1)}
        ==> erh_hecke_l rational_field om {} w *
            cproduct X (\p. erh_hecke_euler_den rational_field om
                             (ideal_generated (ring_of_integers rational_field)
                                {&p}) w) -
            dirichlet_lfunction N c w *
            cproduct X (\p. Cx(&1) - (c:num->complex) p * inv(Cx(&p) cpow w)) =
            Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
    MAP_EVERY EXISTS_TAC [`{z:complex | &1 < Re z}`; `Cx(&2)`] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING];
      ASM_SIMP_TAC[CONNECTED_PUNCTURED_UNIVERSE; DIMINDEX_2; LE_REFL];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [SIMP_TAC[GSYM ANALYTIC_ON_OPEN; OPEN_DIFF; OPEN_UNIV; CLOSED_SING;
          analytic_on; IN_DIFF; IN_UNIV; IN_SING] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`rational_field`; erh_grh_hecke_rat_om;
                       `{}:(real->bool)->bool`; `z:complex`]
          ERH_HECKE_L_ANALYTIC_OFF_ONE) THEN
        ASM_SMT_TAC[FINITE_EMPTY; NUMBER_FIELD_RATIONAL_FIELD;
          analytic_on; ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; ERH_HECKE_EULER_DEN_HOLOMORPHIC;
          NUMBER_FIELD_RATIONAL_FIELD; ERH_GRH_HECKE_RAT_PRIME_PLACE];
        ASM_SIMP_TAC[ETA_AX; HOLOMORPHIC_ON_DIRICHLET_LFUNCTION; IN_DIFF;
          IN_SING];
        MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
        ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET;
          ERH_GRH_HECKE_RAT_DIR_FACTOR_HOLOMORPHIC]];
      ASM_SMT_TAC[RE_CX];
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; CX_INJ] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LIMPT_OF_OPEN THEN
      REWRITE_TAC[IN_ELIM_THM; RE_CX; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_SUB_0] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC ERH_GRH_HECKE_RAT_COMPARE THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; COMPLEX_SUB_0]]);;

let ERH_GRH_HECKE_RAT = prove
 (`!(om:real_adele->complex)
    s. finite_order_hecke_character rational_field om /\
       &0 < Re s /\ Re s < &1 /\
       erh_hecke_l rational_field om {} s = Cx(&0)
       ==> Re s = &1 / &2`,
  ASM_SMT_TAC[ERH_GRH_HECKE_RAT_DIRICHLET_IDENTITY; RE_CX;
    COMPLEX_ENTIRE; CPRODUCT_EQ_0; ERH_GRH_HECKE_RAT_DIR_FACTOR_NONZERO;
      ERH_GRH_DIRICHLET_L_CRITICAL_LINE]);;
