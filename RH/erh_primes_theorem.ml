(* ========================================================================= *)
(* Prime excess from a strip zero off the line (the prime excess lemma,      *)
(* ERH_PRIMES_PRIME_TARGET) for a general number field: the general version  *)
(* of RH/rh_primes_theorem.ml (which is the case K = Q).                     *)
(*                                                                           *)
(* Route: if ERH fails, some number field k inside C has a continuation f    *)
(* with a zero rho, 1/2 < Re rho < 1 (by reflection;                         *)
(* ERH_PRIMES_VIOLATING_FIELD); k lies in a Galois number field l inside C   *)
(* (ERH_PRIMES_EXISTS_TOP_FIELD: a finite Galois subfield of the algebraic   *)
(* numbers); l satisfies erh_primes_frob_analytic                            *)
(* (ERH_PRIMES_FROB_ANALYTIC) and hence has the Chebotarev input             *)
(* (ERH_PRIMES_CHEBOTAREV). The normal closure transfer of zeros is          *)
(* bypassed: by ERH_PRIMES_FROB_ZETA and ERH_PRIMES_ZETA_HAS_RESIDUES the    *)
(* zero rho of f is a pole of the Frobenius series of some g                 *)
(* (ERH_PRIMES_RESIDUE_SUM_ZERO_IFF); the sum of all Frobenius residues      *)
(* vanishes on the real segment (1/2,1) (the Riemann zeta function has no    *)
(* zeros there: k = Q); then the Gaussian explicit formula                   *)
(* (ERH_PRIMES_GAUSSIAN_EXPLICIT), the selection of a dominant pole          *)
(* (ERH_PRIMES_SELECTS) and the rounding to regular bands                    *)
(* (RH_PRIMES_ROUND_STATEMENT of RH/rh_primes_round_proof.ml) give the       *)
(* frequent excess along scales with b a power of q                          *)
(* (ERH_PRIMES_EXCESS_OF_ZERO, ERH_PRIMES_FREQUENTLY_OF_SMOOTHED).           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - No constant names the statement of ERH_PRIMES_PRIME_TARGET (the notes  *)
(*    on its encoding are in RH/erh_primes_target.ml): the Galois field is   *)
(*    inside C. The violating field is inside C too (erh_critical_line of    *)
(*    RH/erh_rational.ml quantifies over the number fields inside C), so     *)
(*    ERH_PRIMES_EXISTS_TOP_FIELD is stated for fields inside C, with the    *)
(*    inclusion I as the embedding of the given field into the Galois        *)
(*    field.                                                                 *)
(*  - ERH_PRIMES_EXCESS_OF_ZERO, ERH_PRIMES_RESIDUE_SUM_ZERO_IFF and         *)
(*    ERH_PRIMES_FREQUENTLY_OF_SMOOTHED are stated for abstract fields       *)
(*    (k:A ring and l:B ring with an embedding i:A->B;                       *)
(*    ERH_PRIMES_FREQUENTLY_OF_SMOOTHED for l alone), Galois group elements  *)
(*    as in RH/erh_primes_frob.ml. In ERH_PRIMES_RESIDUE_SUM_ZERO_IFF the    *)
(*    residues r g are given by a hypothesis on r; the Galois group is       *)
(*    finite by FINITE_GALOIS_GROUP; for all large b is an explicit          *)
(*    threshold b0; ERH_PRIMES_FREQUENTLY_OF_SMOOTHED assumes of the weight  *)
(*    only the two bounds 0 <= w p and w p <= log p / p. The real-segment    *)
(*    sum of residues is ERH_PRIMES_THEOREM_REAL_RESIDUE_SUM, with Q the     *)
(*    prime subfield of l (a number field of degree one) and                 *)
(*    RH_RIEMANN_ZETA_REAL_NE_ZERO of RH/rh_zeta_riemann_real.ml.            *)
(*  - The classical facts on the continuation of the zeta function of a      *)
(*    number field are ERH_HECKE_EXISTS_CONTINUATION and                     *)
(*    ERH_HECKE_CONTINUATION_REFLECTS (RH/erh_hecke_zeta.ml),                *)
(*    ERH_HECKE_CONTINUATION_MERO_ORDER_EQ_0 (RH/erh_hecke_zeta.ml) and      *)
(*    ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA of                *)
(*    RH/erh_rational.ml.                                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/algebraic_numbers.ml";;
needs "RH/erh_primes_target.ml";;
needs "RH/erh_primes_chebotarev_proof.ml";;
needs "RH/erh_primes_dirichlet_api.ml";;
needs "RH/erh_primes_frob_hecke.ml";;
needs "RH/erh_primes_frob_zeta.ml";;
needs "RH/erh_primes_gaussian_proof.ml";;
needs "RH/rh_primes_round_proof.ml";;
needs "RH/erh_primes_select_proof.ml";;
needs "RH/erh_primes_zeta.ml";;
needs "RH/erh_zeta_symmetry.ml";;
needs "RH/erh_hecke_zeta.ml";;
needs "RH/rh_zeta_riemann_real.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reflection lets us assume the zero is on the right.                       *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_VIOLATING_FIELD = prove
 (`~erh_critical_line
   ==> ?(K:complex->bool) (g:complex->complex) (rho:complex).
          number_field (subfield_generated complex_ring K) /\
          erh_is_continuation (subfield_generated complex_ring K) g /\
          &1 / &2 < Re rho /\ Re rho < &1 /\ g rho = Cx(&0)`,
  ASM_SMT_TAC[erh_critical_line; ERH_HECKE_EXISTS_CONTINUATION;
    erh_is_continuation; RE_SUB;
    RE_CX; ERH_HECKE_CONTINUATION_REFLECTS]);;

(* ------------------------------------------------------------------------- *)
(* A Galois number field inside C containing a given one (with the normal    *)
(* closure inside C).                                                        *)
(* ------------------------------------------------------------------------- *)

(* Subfields of the algebraic numbers generate the same fields in C         *)
(* (internal).                                                               *)

let ERH_PRIMES_THEOREM_ALGEBRAIC_SUBFIELD = prove
 (`!e. e subfield_of algebraic_numbers
       ==> e subfield_of complex_ring /\
           subfield_generated algebraic_numbers e =
           subfield_generated complex_ring e`,
  ASM_SMT_TAC[algebraic_numbers;
    SUBRING_SUBFIELD_ALGEBRAIC_OVER; FIELD_EXTENSION_SUBFIELD_GENERATED;
    FIELD_COMPLEX_RING; SUBFIELD_OF_SUBFIELD_GENERATED_EQ;
    SUBFIELD_GENERATED_IDEMPOT_GEN]);;

(* The field generated by a finite generating set of k0 and its Galois      *)
(* closure inside the algebraic numbers (FINITE_GALOIS_SUBFIELDS_FINITE).   *)

let ERH_PRIMES_EXISTS_TOP_FIELD = prove
 (`!K0:complex->bool.
        number_field (subfield_generated complex_ring K0)
        ==> ?K:complex->bool.
                number_field (subfield_generated complex_ring K) /\
                galois_extension
                  (subfield_generated (subfield_generated complex_ring K) {},
                   subfield_generated complex_ring K) I /\
                ring_homomorphism(subfield_generated complex_ring K0,
                                  subfield_generated complex_ring K) I`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FINITELY_GENERATED_EXTENSION o
    CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  REWRITE_TAC[finitely_generated_extension; PRIME_SUBFIELD_SUBFIELD_GENERATED;
              IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:complex->complex`;
                 `subfield_generated algebraic_numbers {}`;
                 `algebraic_numbers`; `b:complex->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_EXTENSION_ALGEBRAIC_NUMBERS;
     NUMBER_FIELD_SUBSET_ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; ALGEBRAIC_NUMBERS_PRIME_SUBFIELD;
              IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ERH_PRIMES_THEOREM_ALGEBRAIC_SUBFIELD) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated complex_ring e) = e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `e:complex->bool` THEN
  ASM_REWRITE_TAC[number_field; RING_CHAR_SUBFIELD_GENERATED;
    RING_CHAR_COMPLEX_RING; PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `subfield_generated complex_ring K0 =
    subfield_generated (subfield_generated complex_ring e)
     (ring_carrier(subfield_generated complex_ring {}) UNION b)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; UNION_SUBSET;
     SUBFIELD_GENERATED_MONO];
    REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION]]);;

(* ------------------------------------------------------------------------- *)
(* Rounding along scales with b a power of q.                                *)
(* ------------------------------------------------------------------------- *)

(* t <= q^t for q >= 2 (internal; as RH_PRIMES_THEOREM_POW_GE).            *)

let ERH_PRIMES_THEOREM_POW_GE = prove
 (`!q t. 2 <= q ==> t <= q EXP t`,
  MESON_TAC[LT_POW2_REFL; EXP_MONO_LE; LE_TRANS; LT_IMP_LE]);;

let ERH_PRIMES_FREQUENTLY_OF_SMOOTHED = prove
 (`!(l:B ring) q P (g:B->B).
        1 < q /\ rh_primes_scale_params P /\
        g IN group_carrier(galois_group(subfield_generated l {},l) I) /\
        (!p. prime p ==> &0 <= erh_primes_prime_weight l g p) /\
        (!p. prime p ==> erh_primes_prime_weight l g p <= log(&p) / &p) /\
        (?b0. !b. b0 <= b
                  ==> ?H. rh_primes_band H /\
                          rh_primes_regular_h b
                            (b EXP rh_primes_scale_params_j P)
                            (rh_primes_scale_params_c P) H /\
                          rh_primes_smoothed b
                            (b EXP rh_primes_scale_params_j P) q H
                            (extension_degree (subfield_generated l {},l) I)
                            (erh_primes_prime_weight l g))
        ==> rh_primes_scale_frequently q P
              (\s. erh_primes_scale_excess l q s
                     (group_inv(galois_group(subfield_generated l {},l) I) g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `b0:num` (LABEL_TAC "sm"))))))) THEN
  REWRITE_TAC[erh_primes_scale_excess] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_INV_INV th]) THEN
  MP_TAC RH_PRIMES_ROUND_STATEMENT THEN
  REWRITE_TAC[rh_primes_round_statement] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `rh_primes_scale_params_j P`]) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[rh_primes_scale_params];
    DISCH_THEN(X_CHOOSE_THEN `b1:num` (LABEL_TAC "rd"))] THEN
  REWRITE_TAC[rh_primes_scale_frequently] THEN X_GEN_TAC `N:num` THEN
  ABBREV_TAC `t = MAX N (MAX b0 (MAX b1 2))` THEN
  ABBREV_TAC `b = q EXP t` THEN
  SUBGOAL_THEN `N <= b /\ b0 <= b /\ b1 <= b /\ 2 <= b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_PRIMES_THEOREM_POW_GE];
    ALL_TAC] THEN
  REMOVE_THEN "sm" (MP_TAC o SPEC `b:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:real#real->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "rd" (MP_TAC o SPEC `b:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`H:real#real->bool`;
    `extension_degree (subfield_generated (l:B ring) {},l) I`;
    `erh_primes_prime_weight (l:B ring) g`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_primes_regular_h];
    DISCH_THEN(X_CHOOSE_THEN `L:real#real->bool`
      (X_CHOOSE_THEN `core:real#real->bool` STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `rh_primes_scale_mk b (b EXP rh_primes_scale_params_j P)
                (t * rh_primes_scale_params_j P) L core H` THEN
  ASM_SMT_TAC[rh_primes_scale; rh_primes_scale_b; rh_primes_scale_m;
    rh_primes_scale_u; rh_primes_scale_l; rh_primes_scale_core; rh_primes_scale_h;
    EXP_EXP]);;

(* ------------------------------------------------------------------------- *)
(* Residue formula for an embedded field (at the pole rh_meromorphic_zeta    *)
(* is zero).                                                                 *)
(* ------------------------------------------------------------------------- *)

(* Cancelling a nonzero degree factor (internal).                           *)

let ERH_PRIMES_THEOREM_SCALE_ZERO = prove
 (`!n v x. ~(n = 0) /\ Cx(&n) * v = --Cx x ==> (v = Cx(&0) <=> x = &0)`,
  ASM_SMT_TAC[CX_INJ; CX_NEG; COMPLEX_ENTIRE]);;

let ERH_PRIMES_RESIDUE_SUM_ZERO_IFF = prove
 (`!(k:A ring) (l:B ring) (i:A->B) (r:(B->B)->complex->complex)
    (f:complex->complex) z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        (!g. g IN group_carrier(galois_group(subfield_generated l {},l) I)
             ==> rh_primes_prime_analytic (erh_primes_prime_weight l g) (r g)
                   (extension_degree (subfield_generated l {},l) I)) /\
        erh_is_continuation k f /\ &1 / &2 < Re z
        ==> (vsum (group_carrier(galois_group(subfield_generated l {},l) I))
                  (\g. if !x. x IN ring_carrier k ==> g(i x) = i x
                       then r g z else Cx(&0)) = Cx(&0) <=>
             ~(rh_meromorphic_zeta f z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p. Cx(&(CARD(erh_hecke_ones (k:A ring) p))) * Cx(rh_primes_d_log p)`;
    `\s. Cx(&(extension_degree (subfield_generated k {},k) I)) *
         vsum (group_carrier
                 (galois_group(subfield_generated (l:B ring) {},l) I))
              (\g. if !x. x IN ring_carrier k ==> g((i:A->B) x) = i x
                   then (r:(B->B)->complex->complex) g s else Cx(&0))`;
    `\s. --Cx(real_of_int
               (erh_hecke_mero_order
                  (rh_meromorphic_zeta (f:complex->complex)) s))`;
    `z:complex`] ERH_PRIMES_HAS_RESIDUES_UNIQUE) THEN
  ASM_SMT_TAC[ERH_PRIMES_FROB_ZETA; ERH_PRIMES_ZETA_HAS_RESIDUES;
    ERH_HECKE_CONTINUATION_MERO_ORDER_EQ_0; ERH_PRIMES_THEOREM_SCALE_ZERO;
      NUMBER_FIELD_DEGREE_POS]);;

(* ------------------------------------------------------------------------- *)
(* The residues of all Frobenius series cancel on the real segment (1/2,1)   *)
(* (k = Q and Riemann zeta has no real zeros there).                         *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_THEOREM_REAL_RESIDUE_SUM = prove
 (`!(l:B ring) (r:(B->B)->complex->complex) x.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        (!g. g IN group_carrier(galois_group(subfield_generated l {},l) I)
             ==> rh_primes_prime_analytic (erh_primes_prime_weight l g) (r g)
                   (extension_degree (subfield_generated l {},l) I)) /\
        &1 / &2 < x /\ x < &1
        ==> vsum (group_carrier(galois_group(subfield_generated l {},l) I))
                 (\g. r g (Cx x)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (l:B ring) {}) /\
    extension_degree (subfield_generated l {},subfield_generated l {}) I = 1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_PRIME_SUBFIELD THEN
    ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
    ALL_TAC] THEN
  MP_TAC(ISPEC `subfield_generated (l:B ring) {}`
    ERH_HECKE_EXISTS_CONTINUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:complex->complex`) THEN
  MP_TAC(ISPECL [`subfield_generated (l:B ring) {}`; `l:B ring`; `I:B->B`;
                 `r:(B->B)->complex->complex`; `f:complex->complex`; `Cx x`]
    ERH_PRIMES_RESIDUE_SUM_ZERO_IFF) THEN
  ASM_REWRITE_TAC[RE_CX; RING_HOMOMORPHISM_SUBFIELD_INCLUSION; I_THM] THEN
  SUBGOAL_THEN `~(rh_meromorphic_zeta f (Cx x) = Cx(&0))`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ERH_IS_CONTINUATION_MEROMORPHIC_ZETA_EQ_RIEMANN_ZETA;
     PRIME_SUBFIELD_SUBFIELD_GENERATED; CX_INJ; RH_RIEMANN_ZETA_REAL_NE_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `a = b ==> a = Cx(&0) ==> b = Cx(&0)`) THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* Prime excess from a zero of an embedded field.                            *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_EXCESS_OF_ZERO = prove
 (`!(k:A ring) (l:B ring) (i:A->B) (f:complex->complex) rho q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) i /\
        galois_extension(subfield_generated l {},l) I /\
        erh_primes_frob_analytic l /\
        erh_is_continuation k f /\
        &1 / &2 < Re rho /\ Re rho < &1 /\ f rho = Cx(&0) /\ 1 < q
        ==> ?h P. h IN group_carrier(galois_group(subfield_generated l {},l) I) /\
                  rh_primes_scale_params P /\
                  rh_primes_scale_frequently q P
                    (\s. erh_primes_scale_excess l q s h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `erh_primes_frob_analytic (l:B ring)` THEN
  REWRITE_TAC[erh_primes_frob_analytic] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `r:(B->B)->complex->complex`) THEN
  ABBREV_TAC
   `G = group_carrier(galois_group(subfield_generated (l:B ring) {},l) I)` THEN
  SUBGOAL_THEN `FINITE(G:(B->B)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP; number_field];
    ALL_TAC] THEN
  MP_TAC(ISPEC `G:(B->B)->bool` ERH_PRIMES_SELECTS) THEN
  REWRITE_TAC[erh_primes_selects] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`erh_primes_prime_weight (l:B ring)`; `r:(B->B)->complex->complex`;
    `extension_degree (subfield_generated (l:B ring) {},l) I`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_PRIMES_GAUSSIAN_EXPLICIT];
      ASM_SMT_TAC[rh_primes_prime_analytic; RE_CX];
      ASM_SMT_TAC[ERH_PRIMES_PRIME_ANALYTIC_CONJ];
      ASM_SMT_TAC[ERH_PRIMES_THEOREM_REAL_RESIDUE_SUM];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `i:A->B`;
                     `r:(B->B)->complex->complex`; `f:complex->complex`;
                     `rho:complex`] ERH_PRIMES_RESIDUE_SUM_ZERO_IFF) THEN
      ASM_SMT_TAC[rh_meromorphic_zeta; complex_div; COMPLEX_MUL_LZERO;
        COMPLEX_VEC_0; VSUM_EQ_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `J0:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAX J0 100000`) THEN
  REWRITE_TAC[ARITH_RULE `J0 <= MAX J0 100000`] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` (X_CHOOSE_THEN `c:real`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `group_inv(galois_group(subfield_generated (l:B ring) {},l) I) g` THEN
  EXISTS_TAC `(MAX J0 100000,c:real)` THEN
  SUBGOAL_THEN `rh_primes_scale_params (MAX J0 100000,c:real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_scale_params; rh_primes_scale_params_j;
     rh_primes_scale_params_c];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ERH_PRIMES_FREQUENTLY_OF_SMOOTHED THEN
  ASM_SIMP_TAC[ERH_PRIMES_PRIME_WEIGHT_NONNEG; ERH_PRIMES_PRIME_WEIGHT_LE;
               rh_primes_scale_params_j; rh_primes_scale_params_c] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime excess lemma.                                                   *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_PRIME_TARGET = prove
 (`~erh_critical_line
        ==> ?K:complex->bool.
              number_field (subfield_generated complex_ring K) /\
              galois_extension
                (subfield_generated (subfield_generated complex_ring K) {},
                 subfield_generated complex_ring K) I /\
              erh_primes_chebotarev (subfield_generated complex_ring K) /\
              !q. prime q
                  ==> ?h P. h IN group_carrier
                                   (galois_group
                                     (subfield_generated
                                        (subfield_generated complex_ring K) {},
                                      subfield_generated complex_ring K) I) /\
                            rh_primes_scale_params P /\
                            rh_primes_scale_frequently q P
                              (\s. erh_primes_scale_excess
                                   (subfield_generated complex_ring K) q s h)`,
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ERH_PRIMES_VIOLATING_FIELD) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`K0:complex->bool`; `f:complex->complex`; `rho:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_PRIMES_EXISTS_TOP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:complex->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `K:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ERH_PRIMES_CHEBOTAREV; ERH_PRIMES_FROB_ANALYTIC]; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:complex`,`:A`] ERH_PRIMES_EXCESS_OF_ZERO) THEN
  ASM_SMT_TAC[PRIME_GE_2; ERH_PRIMES_FROB_ANALYTIC]);;
