(* ========================================================================= *)
(* GRH for the Hecke L-functions of abelian extensions (the other part is    *)
(* RH/grh_abelian.ml): the product over the characters of a finite           *)
(* abelian group at one element, and the local identity at a place P of k    *)
(* unramified in an abelian extension l/k: the product of the inverse Euler  *)
(* factors of the Dedekind zeta function of l at the places of l above P is  *)
(* the product over the characters chi of Gal(l/k) of                        *)
(* 1 - chi(Frob_P) N(P)^-s.                                                  *)
(*                                                                           *)
(* Used in RH/grh_abelian.ml (the factorization of the Dedekind zeta         *)
(* function of l and the theorems ERH_GRH_HECKE_ABELIAN,                     *)
(* ERH_GRH_ARTIN_ABELIAN).                                                   *)
(*                                                                           *)
(* Notation: k:A ring and l:B ring are number fields, h:A->B with            *)
(* ring_homomorphism(k,l) h, galois_extension(k,l) h and                     *)
(* abelian_group(galois_group(k,l) h); G = galois_group(k,l) h; its          *)
(* characters are erh_hecke_dual G (RH/erh_hecke_dual.ml, the extensional    *)
(* homomorphisms into unit_group complex_ring). The places of l above a      *)
(* finite place P of k are tr_arith_fin_place_above k l h P                  *)
(* (Tensor/tr_arith_place_relative_lemmas.ml). artin_unramified_at and       *)
(* artin_local_value (FLT/artinabelian.ml) use the prime of l above P        *)
(* chosen by the Hilbert choice there.                                       *)
(*                                                                           *)
(*  - ERH_GRH_DUAL_CHARPROD: for G finite abelian and x in G, the            *)
(*    product over erh_hecke_dual G of 1 - chi(x) y is                       *)
(*    (1 - y^f)^(CARD G DIV f), f the order of x (ERH_GRH_CHARPROD of        *)
(*    RH/erh_grh_factor.ml with ERH_HECKE_DUAL_ORTHOGONALITY).               *)
(*  - ERH_GRH_ABOVE_EQ: the places of l above P are the primes of the        *)
(*    integers of l containing the image of P; ERH_GRH_PRIME_ABOVE_EXISTS:   *)
(*    there is one; ERH_GRH_FINITE_GALOIS: l/k is finite and G is finite.    *)
(*  - ERH_GRH_INERTIA_TRIVIAL: an inertia group on which every character of  *)
(*    G is trivial is trivial (the characters separate the points of G,      *)
(*    ERH_HECKE_DUAL_SEPARATES).                                             *)
(*  - ERH_GRH_LOCAL_CORE: at a prime Q0 above P with trivial inertia group,  *)
(*    the product over the places Q above P of 1 - N(Q)^-s is the product    *)
(*    over the characters of 1 - chi(Frob_Q0) N(P)^-s. Proof: all Q are      *)
(*    conjugate to Q0 (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE), so N(Q) =      *)
(*    N(Q0) = N(P)^f (NUMBER_FIELD_IDEAL_NORM_CONJUGATE,                     *)
(*    IDEAL_NORM_RESIDUE_DEGREE), f the residue degree, which is the order   *)
(*    of Frob_Q0 (NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS); there are r   *)
(*    places with r f = [l:k] = CARD G (NUMBER_FIELD_DECOMPOSITION_GROUP,    *)
(*    GALOIS_EXTENSION_EQ_CARD), and ERH_GRH_DUAL_CHARPROD gives the other   *)
(*    side.                                                                  *)
(*  - ERH_GRH_ABELIAN_LOCAL: the same with artin_local_value chi P, if       *)
(*    every character of G is unramified at P (artin_unramified_at).         *)
(*                                                                           *)
(* Overload priority: complex (stated in the preamble).                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/nf_decomposition.ml";;
needs "Tensor/tr_arith_place_relative_lemmas.ml";;
needs "RH/erh_hecke_dual.ml";;
needs "RH/erh_hecke_cft.ml";;
needs "RH/erh_grh_factor.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The product over the characters of a finite abelian group.                *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_DUAL_CHARPROD = prove
 (`!(G:B group) x y.
        FINITE(group_carrier G) /\ abelian_group G /\ x IN group_carrier G
        ==> cproduct (erh_hecke_dual G) (\chi. Cx(&1) - chi x * y) =
            (Cx(&1) - y pow group_element_order G x)
            pow (CARD(group_carrier G) DIV group_element_order G x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_DUAL_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`erh_hecke_dual(G:B group)`; `\chi:B->complex. chi x`;
                 `group_element_order G (x:B)`; `y:complex`]
    ERH_GRH_CHARPROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_DUAL_IMP_HOMOMORPHISM; GROUP_HOMOMORPHISM_POW;
     ERH_HECKE_DUAL_ID; GROUP_POW_ELEMENT_ORDER;
     GROUP_POW_UNIT_GROUP_COMPLEX_RING];
    X_GEN_TAC `j:num` THEN
    TRANS_TAC EQ_TRANS
     `vsum (erh_hecke_dual G) (\chi:B->complex. chi(group_pow G x j))` THEN
    ASM_SMT_TAC[VSUM_EQ; ERH_HECKE_DUAL_IMP_HOMOMORPHISM;
      GROUP_HOMOMORPHISM_POW; GROUP_POW_UNIT_GROUP_COMPLEX_RING;
      ERH_HECKE_DUAL_ORTHOGONALITY; GROUP_POW; GROUP_POW_EQ_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Places above P, finiteness of the Galois group, trivial inertia.          *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_ABOVE_EQ = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        P IN tr_arith_fin_place k
        ==> tr_arith_fin_place_above k l h P =
            {Q | prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_arith_fin_place_above; tr_arith_fin_place; IN_ELIM_THM;
              tr_arith_fin_place_comap] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN SET_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; RING_OF_INTEGERS_SUBSET;
      PRIME_IDEAL_IMP_SUBSET]]);;

let ERH_GRH_PRIME_ABOVE_EXISTS = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        P IN tr_arith_fin_place k
        ==> ?Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_ABOVE_NONEMPTY) THEN
  ASM_SIMP_TAC[ERH_GRH_ABOVE_EQ] THEN SET_TAC[]);;

let ERH_GRH_FINITE_GALOIS = prove
 (`!(k:A ring) (l:B ring) h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h /\
            FINITE(group_carrier(galois_group(k,l) h))`,
  ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD;
    FINITE_GALOIS_GROUP]);;

let ERH_GRH_INERTIA_TRIVIAL = prove
 (`!(k:A ring) (l:B ring) h Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        abelian_group(galois_group(k,l) h) /\
        (!chi s. chi IN erh_hecke_dual(galois_group(k,l) h) /\
                 s IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q)
                 ==> chi s = Cx(&1))
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`,
  ASM_SMT_TAC[ERH_GRH_FINITE_GALOIS; inertia_group;
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; ERH_HECKE_DUAL_SEPARATES; GROUP_ID;
      INERTIA_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The local identity at an unramified place.                                *)
(* ------------------------------------------------------------------------- *)

let ERH_GRH_LOCAL_CORE = prove
 (`!(k:A ring) (l:B ring) h P Q0 s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        P IN tr_arith_fin_place k /\
        prime_ideal (ring_of_integers l) Q0 /\ IMAGE h P SUBSET Q0 /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q0) = {I}
        ==> cproduct (tr_arith_fin_place_above k l h P)
              (\Q. Cx(&1) - inv(Cx(&(ideal_norm (ring_of_integers l) Q))
                                cpow s)) =
            cproduct (erh_hecke_dual(galois_group(k,l) h))
              (\chi. Cx(&1) -
                     chi(frobenius_element (k,l) h (ring_of_integers l) Q0) *
                     inv(Cx(&(ideal_norm (ring_of_integers k) P)) cpow s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_GRH_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
    GEN_REWRITE_RULE RAND_CONV [tr_arith_fin_place]) THEN
  MAP_EVERY (fun (th,tac) ->
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `Q0:B->bool`]
      th) THEN tac THEN STRIP_TAC)
   [NUMBER_FIELD_PRIME_IDEAL_ABOVE,ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP,ASM_REWRITE_TAC[];
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS,ASM_REWRITE_TAC[];
    NUMBER_FIELD_FROBENIUS_ELEMENT,
    ASM_REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    NUMBER_FIELD_DECOMPOSITION_GROUP,ASM_REWRITE_TAC[MULT_CLAUSES]] THEN
  ABBREV_TAC
   `F0 = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q0` THEN
  ABBREV_TAC `f = residue_degree (ring_of_integers k,ring_of_integers l)
                    (h:A->B) Q0` THEN
  ABBREV_TAC `y = inv(Cx(&(ideal_norm (ring_of_integers k) (P:A->bool)))
                      cpow s)` THEN
  ASM_SIMP_TAC[ERH_GRH_DUAL_CHARPROD] THEN
  SUBGOAL_THEN
   `ideal_norm (ring_of_integers l) (Q0:B->bool) =
    ideal_norm (ring_of_integers k) (P:A->bool) EXP f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `Q0:B->bool`] IDEAL_NORM_RESIDUE_DEGREE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
    DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPEC_ALL RING_OF_INTEGERS_SUBSET) THEN
    UNDISCH_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
    UNDISCH_TAC `{a | a IN ring_carrier k /\ (h:A->B) a IN Q0} = P` THEN
    SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (tr_arith_fin_place_above k l (h:A->B) P)
      (\Q. Cx(&1) - y pow f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; ERH_GRH_ABOVE_EQ] THEN
    ASM_SMT_TAC[NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE;
      NUMBER_FIELD_IDEAL_NORM_CONJUGATE; CPOW_NUM_EXP; COMPLEX_POW_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABOVE_FINITE; CPRODUCT_CONST;
    FINITE_GROUP_ELEMENT_ORDER_NONZERO; GALOIS_EXTENSION_EQ_CARD; DIV_MULT;
      ERH_GRH_ABOVE_EQ]);;

let ERH_GRH_ABELIAN_LOCAL = prove
 (`!(k:A ring) (l:B ring) h P s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        P IN tr_arith_fin_place k /\
        (!chi. chi IN erh_hecke_dual(galois_group(k,l) h)
               ==> artin_unramified_at (k,l) h chi P)
        ==> cproduct (tr_arith_fin_place_above k l h P)
              (\Q. Cx(&1) - inv(Cx(&(ideal_norm (ring_of_integers l) Q))
                                cpow s)) =
            cproduct (erh_hecke_dual(galois_group(k,l) h))
              (\chi. Cx(&1) - artin_local_value (k,l) h chi P *
                              inv(Cx(&(ideal_norm (ring_of_integers k) P))
                                  cpow s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_GRH_PRIME_ABOVE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SELECT_RULE) THEN
  ABBREV_TAC `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\
                       IMAGE (h:A->B) P SUBSET Q` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[artin_unramified_at]) THEN
  ASM_REWRITE_TAC[artin_local_value; artin_unramified_at] THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l) Q0) = {I}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_GRH_INERTIA_TRIVIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ERH_GRH_LOCAL_CORE]);;
